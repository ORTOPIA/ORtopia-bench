from pathlib import Path
import hashlib, json, sys, importlib.util
def check(pid,instance,solution,scratch):
    if not __debug__:raise RuntimeError('Run without -O')
    try:
        data=Path(instance)
        file=Path(solution)
        packet=json.loads(file.read_bytes())
        if pid!='P0502' or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(data.read_bytes()).hexdigest() or packet.get('instance_id')!='empirical_01':
            return dict(passed=False,category='input_mismatch')
        where=Path(__file__).resolve().parents[1]/'solver_code'/'real'/'empirical_01'
        sys.path.insert(0,str(where))
        try:
            spec=importlib.util.spec_from_file_location('model_'+pid,where/'model.py')
            mod=importlib.util.module_from_spec(spec)
            sys.modules[spec.name]=mod
            spec.loader.exec_module(mod)
            x=json.loads(data.read_bytes())
            d=packet['decisions']
            z=dict(passed=None,category='divergent',value=None,reason='No finite undiscounted objective',proof=json.loads(json.dumps(mod.prove(x),default=str)))
            if isinstance(z,dict) and 'passed' in z:return z
            if isinstance(z,dict):value=z.get('objective',z.get('value',None))
            else:value=z
            return dict(passed=True,category='verified',optimality_checked=False,value=value,details=z if isinstance(z,dict) else None)
        finally:
            sys.path.pop(0)
    except Exception as e:
        return dict(passed=False,category='invalid',reason=type(e).__name__+' '+str(e)[:200])
