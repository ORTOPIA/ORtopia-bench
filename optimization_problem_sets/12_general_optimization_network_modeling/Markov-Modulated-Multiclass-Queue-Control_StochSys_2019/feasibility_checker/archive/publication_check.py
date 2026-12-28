from pathlib import Path
from fractions import Fraction as F
from decimal import Decimal
import hashlib,importlib.util,json,math,sys
ROOT=Path(__file__).resolve().parent
def module(name):
    p=ROOT/name;spec=importlib.util.spec_from_file_location('_validate_'+p.stem,p);m=importlib.util.module_from_spec(spec)
    sys.path.insert(0,str(ROOT))
    try:spec.loader.exec_module(m)
    finally:sys.path.remove(str(ROOT))
    return m
def squared_allocation_norm(u,d):
    """Read a constant rational policy, check the simplex, and return its squared norm."""
    import array
    import base64
    import sys
    import zlib
    if not isinstance(u,dict) or set(u)!={"kind","u_exact"} or u["kind"]!="constant":
        raise ValueError("Expected a constant allocation")
    spec=u["u_exact"]
    if isinstance(spec,list):
        if len(spec)!=d:
            raise ValueError("Wrong number of classes")
        total=norm=F(0)
        for value in spec:
            part=F(str(value))
            if part<0:
                raise ValueError("Negative class allocation")
            total+=part
            norm+=part*part
        if total!=1:
            raise ValueError("Class allocations must sum to one")
        return norm
    if (not isinstance(spec,dict) or set(spec)!={"encoding","length","denominator","numerators"}
            or spec["encoding"]!="u32_le_zlib" or type(spec["length"]) is not int or spec["length"]!=d
            or type(spec["denominator"]) is not int or spec["denominator"]<=0):
        raise ValueError("Invalid compressed rational allocation")
    try:
        raw=base64.b64decode(spec["numerators"],validate=True)
        stream=zlib.decompressobj()
        data=stream.decompress(raw,4*d+1)
    except (ValueError,zlib.error) as error:
        raise ValueError("Invalid allocation encoding") from error
    if len(data)!=4*d or not stream.eof or stream.unused_data:
        raise ValueError("Incorrect compressed allocation length")
    nums=array.array("I")
    if nums.itemsize!=4:
        raise ValueError("A four-byte unsigned array is required")
    nums.frombytes(data)
    if sys.byteorder!="little":
        nums.byteswap()
    den=spec["denominator"]
    if sum(nums)!=den:
        raise ValueError("Class allocations must sum to one")
    return F(sum(n*n for n in nums),den*den)


def check(instance_path,solution_path):
    try:
        i=Path(instance_path);raw=i.read_bytes();d=json.loads(raw);v=json.loads(Path(solution_path).read_bytes())
        s=v.get('decisions',v.get('decision_variables',v.get('solution',v)))
        if not isinstance(s,dict):return False
        u=s.get('U',s.get('variables',{}).get('U'));case=json.loads(raw,parse_float=Decimal);case.pop('metadata',None)
        real=module('artifacts/diffusion_backend.py').evaluate(case);count=case['d']
        if isinstance(u, list):
            if set(s).difference({"U","instance_id","objective_value","objective","status","sense"}):
                raise ValueError("Ambiguous allocation")
            if u and all(type(t) is float and t==float(F(1,count)) for t in u):
                # Uniform binary64 presentation. Do not apply a tolerance
                # to arbitrary unbalanced vectors or to exact rational data.
                u=[str(F(1,count)) for _ in u]
            u={"kind":"constant","u_exact":u}
        if 'rate_profile' in case:
            if real['status']!='optimal':return False
            norm=squared_allocation_norm(u,count)
            if str(s.get('status','')).upper()=='OPTIMAL' and norm!=F(1,count):return False
            expected=real['numerical']['vertex_cost']*float(norm)**(float(case['m'])/2)
            valid = 'objective_value' not in s or (type(s['objective_value']) in (int,float) and
                math.isfinite(s['objective_value']) and math.isclose(s['objective_value'],expected,rel_tol=1e-10,abs_tol=0))
            return dict(passed=True, objective_recomputed=expected) if valid else False
        if real['status']!='optimal' or u['kind']!='constant' or len(u['u_exact'])!=count or any(F(str(z))!=F(1,count) for z in u['u_exact']):return False
        value = real['numerical']['objective']
        if 'objective_value' in s and not math.isclose(s['objective_value'],value,rel_tol=1e-10,abs_tol=1e-12):
            return False
        return dict(passed=True, objective_recomputed=value)
    except (AssertionError,KeyError,TypeError,ValueError,IndexError,ArithmeticError,OSError,AttributeError):
        return False
