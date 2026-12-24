from __future__ import annotations
def solve(mod,d,witness):
    ins=mod.validate_instance(d);m,v=mod.build_model(ins);m.Params.BarQCPConvTol=1e-9;m.optimize()
    s=mod.extract_solution(m,v,ins['n'],ins['m'])
    assert s and m.Status in (2,13)
    a=s['alpha'];w=s['w'];l=s['lambda_1'];ep=d['epsilon'];b=s['beta'];eta=d['eta']
    err=max(abs(sum(a)-1),max(-min(a),0),abs(a[-1]),sum(z*z for z in a)-(1-w)*ep*l)
    for k,ret in enumerate(d['sample_outcomes']):
        y=sum(z*t for z,t in zip(a,ret));res=y-b-eta/2;z=s['z'][k];th=s['theta'][k]
        eq=ep*(th+ins['distances'][k]*l+s['lambda_2'])+eta**2/4+eta*b
        err=max(err,res**2-w*z,abs(eq-z),-th,-z)
    obj=d['rho']*l+ep*s['lambda_2']+sum(s['theta'])/len(s['theta'])
    err=max(err,abs(obj-m.ObjVal),-w,w-1,-l)
    assert err<2e-6, err
    return dict(status='Optimal' if m.Status==2 else 'Suboptimal',objective_value=m.ObjVal,decisions=s,validation=dict(passed=True,max_violation=err))
