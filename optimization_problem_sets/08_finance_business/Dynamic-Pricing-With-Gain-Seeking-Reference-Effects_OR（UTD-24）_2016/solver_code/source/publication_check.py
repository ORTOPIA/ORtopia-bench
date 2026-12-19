"""Check a submitted policy or certificate using this problem's mathematical verifier."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

def check(instance_path, solution_path):
    with tempfile.TemporaryDirectory() as directory:
        report_path = Path(directory) / "verification.json"
        command = [sys.executable, "-B", str(Path(__file__).with_name('check_feasibility.py')),
                   "--instance", str(Path(instance_path).resolve()), "--solution",
                   str(Path(solution_path).resolve()), "--output", str(report_path)]
        result = subprocess.run(command, capture_output=True)
        if not report_path.is_file():
            return {"passed": False, "error": "The mathematical verifier did not produce a report"}
        with report_path.open(encoding="utf-8") as stream:
            report = json.load(stream)
        if result.returncode and report.get("passed") is True:
            return {"passed": False, "error": "The verifier did not complete successfully"}
        return report

def path_coefficients(solution):
    from decimal import Decimal, localcontext
    from fractions import Fraction
    def dec(s):
        v=Fraction(s)
        return Decimal(v.numerator)/Decimal(v.denominator)
    with localcontext() as ctx:
        ctx.prec=110
        root=dec(solution['certificate']['radicand']).sqrt()
        def scalar(s):
            return dec(s[0])+dec(s[1])*root if isinstance(s,list) else dec(s)
        names=('loss','gain')
        w=[[scalar(q) for q in solution['certificate']['pieces'][b]] for b in names]
        diff=tuple(float(a-b) for a,b in zip(*w))
        policy=solution['actions']['rules']
        rules=tuple(tuple(float(scalar(policy[b][k])) for k in ('intercept','slope')) for b in names)
        return diff,rules

def path_wire(values):
    import zlib,base64
    return base64.b64encode(zlib.compress(values.astype('<f8',copy=False).tobytes(),6)).decode('ascii')

def read_path(token,count):
    import zlib,base64,numpy as np
    stream=zlib.decompressobj()
    if not isinstance(token,str) or len(token)>count*14+256:raise ValueError('invalid trajectory encoding')
    raw=stream.decompress(base64.b64decode(token,validate=True),count*8+1)
    if not stream.eof or stream.unused_data or stream.unconsumed_tail or len(raw)!=count*8:raise ValueError('trajectory length mismatch')
    values=np.frombuffer(raw,dtype='<f8')
    if not np.isfinite(values).all():raise ValueError('nonfinite path')
    return values

def verify_path(data,solution,checks):
    import numpy as np
    n=int(data['explicit_periods'])
    trajectory=solution['time_trajectory']
    if trajectory['representation']!='normalized_f64le_zlib_base64' or trajectory['periods']!=n:raise ValueError('wrong trajectory metadata')
    native=trajectory['native_model']
    if native['variables']!=2*n or native['linear_constraints']!=2*n or native['status']!='OPTIMAL':raise ValueError('wrong native dimensions/status')
    x0=float(data['r_0']*data['a']/data['b']);h=float(data['alpha'])
    r=read_path(trajectory['next_reference_prices'],n);p=read_path(trajectory['posted_prices'],n)
    prev=np.empty(n);prev[0]=x0;prev[1:]=r[:-1]
    diff,rule=path_coefficients(solution); sw=diff[0]+prev*(diff[1]+prev*diff[2])
    cap=float(data['U']*data['a']/data['b'])
    if min(p.min(),r.min())< -1e-9 or max(p.max(),r.max())>cap+1e-9:raise ValueError('price or state bounds')
    if np.max(abs(r-h*prev-(1-h)*p))>3e-9:raise ValueError('reference transition')
    best=np.where(sw>=0,rule[0][0]+rule[0][1]*prev,rule[1][0]+rule[1][1]*prev)
    if np.max(abs(p-best))>3e-9:raise ValueError('posted price fails optimal Bellman policy')
    checks.append({'test':'all dates: posted prices attain the already verified global Bellman policy; reference states satisfy the original dynamics','periods':n,'native_variables':2*n,'native_linear_constraints':2*n,'terminal_discount_weight':str(float(data['gamma'])**n)})


