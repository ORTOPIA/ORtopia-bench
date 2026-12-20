from pathlib import Path
from fractions import Fraction as F
import hashlib,importlib.util,json,math,sys
ROOT=Path(__file__).resolve().parent
def check(instance_path,solution_path):
    try:
        i=Path(instance_path);raw=i.read_bytes();d=json.loads(raw);v=json.loads(Path(solution_path).read_bytes())
        s=v.get('decisions',v.get('decision_variables',v.get('solution',v)))
        if not isinstance(s,dict):return False
        p=s.get('policy',s.get('variables',{}).get('policy'));T=d['T']
        if type(T)!=int or T<2:return False
        u,b,w,k,c,h,ell,x=(F(str(d[z])) for z in ('u','b','w','k','c','h0','ell','x1'))
        H=(u-w)/2;g=ell*w/2;j=g-c*c*w/(2*ell);z=u-c*w/ell
        if not (u>3*w>0 and min(b,k,h,c)>0 and ell>=1 and c<ell and abs(x)<=w and ell*H-g>=2*k and (ell-c)*H-j>=2*k and u>b*(1-c) and 1>x and 2*(u-w)>1):return False
        if [F(str(p[t])) for t in ('price','ordinary_target','terminal_target')]!=[1,u,z]:return False
        val=(1-c)*u-k-h-g+(c*x+g-j)/T
        valid = ('strict_orders' not in p or p['strict_orders']==T) and ('objective_value' not in s or math.isclose(s['objective_value'],float(val),abs_tol=1e-8,rel_tol=1e-10))
        return dict(passed=True, objective_exact=str(val)) if valid else False
    except (AssertionError,KeyError,TypeError,ValueError,IndexError,ArithmeticError,OSError,AttributeError):
        return False
