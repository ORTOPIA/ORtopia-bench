import math,time
import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize

def solve(d):
    if d.get("compact_ship_precedence"):
        from dock_workforce import solve_dock
        return solve_dock(d)
    V=range(len(d['SV']));P=range(1,d['P']+1);J=range(1,d['T']+1);G=range(1,d['C']+1);I=range(1,d['I']+1);T=d['T'];NP=d['P'];C=d['C'];eta=d['eta']
    H={k:d['SV'][k]['H_k'] for k in V};R={k:d['SV'][k]['R_k'] for k in V};L={k:d['L_k_offset'][str(k)] for k in V}
    m=gp.Model('P206_source_recovered');m.Params.Threads=2;m.Params.TimeLimit=3600;m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-9
    binary=lambda *sets,name:m.addVars(*sets,vtype=GRB.BINARY,name=name)
    pi=binary(V,P,name='pi');sig=binary(V,P,name='sigma');ab=binary(V,J,name='alpha');be=binary(V,J,name='beta');ga=binary(V,J,name='gamma');pairs=[(k,l) for k in V for l in V if k!=l];x=binary(pairs,name='x');y=binary(pairs,name='y')
    Q=binary(G,P,J,name='Q');S=binary(G,P,J,name='S');X=binary(I,G,J,name='X');Z=binary(V,P,J,name='Z')
    b=m.addVars(V,lb=0,name='b');t=m.addVars(V,lb=0,name='t');c=m.addVars(V,lb=0,name='c');omega=m.addVars(J,G,lb=0,name='omega');theta=m.addVars(J,G,lb=0,name='theta');lam=m.addVars(J,P,G,lb=0,name='lambda');mu=m.addVars(V,P,J,lb=0,name='mu');delta=m.addVars(V,P,J,lb=0,name='delta');gam=m.addVars(V,P,lb=0,name='Gamma')
    def row(expr,name,*ix):m.addConstr(expr,name=name+'_'+('_'.join(map(str,ix))))
    for k in V:
        for l in V:
            if k<l:
                row(x[l,k]+x[k,l]+y[l,k]+y[k,l]>=1,'e2',k,l);row(x[l,k]+x[k,l]<=1,'e3',k,l);row(y[l,k]+y[k,l]<=1,'e4',k,l)
        row(t[k]>=R[k],'e5',k);row(b[k]<=NP-H[k],'e6',k);row(b[k]==gp.quicksum(p*pi[k,p] for p in P),'e7',k);row(gp.quicksum(sig[k,p] for p in P)==H[k],'e8',k);row(gp.quicksum(pi[k,p] for p in P)==1,'e9',k)
        for p in P:
            if p>1:row(pi[k,p]>=sig[k,p]-sig[k,p-1],'e10',k,p);row(pi[k,p]<=1-sig[k,p-1],'e13',k,p)
            else:row(pi[k,p]>=sig[k,p],'e11',k)
            row(pi[k,p]<=sig[k,p],'e12',k,p)
            for l in V:
                if k!=l:row(y[k,l]+gp.quicksum(pi[k,mm] for mm in range(max(p-H[k]+1,1),NP+1))+pi[l,p]<=2,'e14',k,l,p)
        row(t[k]==gp.quicksum(j*ab[k,j] for j in J),'e15',k);row(gp.quicksum(ab[k,j] for j in J)==1,'e17',k)
        for j in J:
            row(c[k]>=(j+1)*be[k,j],'e16',k,j)
            if j>1:row(ab[k,j]>=be[k,j]-be[k,j-1],'e18',k,j);row(ab[k,j]<=1-be[k,j-1],'e21',k,j)
            else:row(ab[k,j]>=be[k,j],'e19',k,j)
            row(ab[k,j]<=be[k,j],'e20',k,j)
            for l in V:
                if k!=l:
                    for rr in range(max(1,j-1),T+1):row(x[k,l]+be[k,rr]+be[l,j]<=2,'e22',k,l,j,rr)
            if j<T:row(ga[k,j]>=be[k,j]-be[k,j+1],'e23',k,j);row(ga[k,j]<=1-be[k,j+1],'e26',k,j)
            else:row(ga[k,j]>=be[k,j],'e24',k)
            row(ga[k,j]<=be[k,j],'e25',k,j)
        row(gp.quicksum(ga[k,j] for j in J)==1,'e27',k);row(c[k]==gp.quicksum((j+1)*ga[k,j] for j in J),'e28',k);row(c[k]>=t[k]+gp.quicksum(be[k,j] for j in J),'e29',k)
    for j in J:
        for g in G:
            bg=d['B_gj'][str(g)][str(j)];row(gp.quicksum(S[g,p,j] for p in P)==1,'e30',g,j)
            row(gp.quicksum(X[i,g,j] for i in I)<=bg,'e34',g,j);row(gp.quicksum(Q[g,p,j] for p in P)<=omega[j,g],'e37',j,g)
            row(omega[j,g]<=d['U']*gp.quicksum(Q[g,p,j] for p in P),'e44',j,g);row(theta[j,g]<=gp.quicksum(d['E_i'][str(i)]*X[i,g,j] for i in I),'e46',j,g);row(theta[j,g]<=omega[j,g]*d['d'],'e47',j,g)
            for i in I:row(X[i,g,j]<=gp.quicksum(Q[g,p,j] for p in P),'e35',i,g,j)
            for p in P:
                row(gp.quicksum(S[gg,pp,j] for gg in G if gg<g for pp in P if pp>p)<=C*NP*(1-S[g,p,j]),'e32',g,p,j)
                row(Q[g,p,j]<=bg*S[g,p,j],'e33',g,p,j);row(Q[g,p,j]<=gp.quicksum(X[i,g,j] for i in I),'e36',g,p,j)
                row(lam[j,p,g]<=theta[j,g],'e48',j,p,g);row(lam[j,p,g]<=eta*Q[g,p,j],'e49',j,p,g);row(lam[j,p,g]>=theta[j,g]-(1-Q[g,p,j])*eta,'e50',j,p,g)
        for p in P:row(gp.quicksum(S[g,p,j] for g in G)<=1,'e31',j,p);row(gp.quicksum(Q[g,p,j] for g in G)<=gp.quicksum(delta[k,p,j] for k in V),'e58',p,j)
        for i in I:row(gp.quicksum(X[i,g,j] for g in G)<=d['A_ij'][str(i)][str(j)],'e38',i,j)
        row(gp.quicksum(omega[j,g] for g in G)<=d['Omega_j'][str(j)],'e45',j)
    for k in V:
        for p in P:
            # Bay q starts at1. L[k,0]=0; nonexistent pi indices are zero.
            row(gam[k,p]==gp.quicksum(L[k][str(q)]*pi[k,p-q+1] for q in range(1,min(H[k],p)+1)),'e54',k,p)
            row(gp.quicksum(mu[k,p,j] for j in J)>=gam[k,p],'e55',k,p)
            for j in J:
                row(Z[k,p,j]<=sig[k,p],'e39',k,p,j);row(Z[k,p,j]<=be[k,j],'e40',k,p,j);row(Z[k,p,j]>=sig[k,p]+be[k,j]-1,'e41',k,p,j)
                row(t[k]<=j*Z[k,p,j]+(1-Z[k,p,j])*T,'e42',k,p,j);row(c[k]>=(j+1)*Z[k,p,j],'e43',k,p,j)
                total=gp.quicksum(lam[j,p,g] for g in G);row(mu[k,p,j]<=total,'e51',k,p,j);row(mu[k,p,j]<=eta*Z[k,p,j],'e52',k,p,j);row(mu[k,p,j]>=total-(1-Z[k,p,j])*eta,'e53',k,p,j)
                row(delta[k,p,j]==gam[k,p]-gp.quicksum(mu[k,p,r] for r in range(1,j)),'e56' if j==1 else 'e57',k,p,j)
    m.setObjective(gp.quicksum(c[k] for k in V))
    var=dict(pi=pi,sig=sig,ab=ab,be=be,ga=ga,x=x,y=y,Q=Q,S=S,X=X,Z=Z,b=b,t=t,c=c,omega=omega,theta=theta,lam=lam,mu=mu,delta=delta,gam=gam)
    warm_start(m,d,var)
    checked_optimize(m);status={2:'OPTIMAL',3:'INFEASIBLE',9:'TIME_LIMIT'}.get(m.Status,str(m.Status));out={'status':status,'objective':m.ObjVal if m.SolCount else None,'best_bound':m.ObjBound if m.Status not in (3,4,5) else None,'mip_gap':m.MIPGap if m.SolCount else None,'runtime_seconds':m.Runtime}
    if m.SolCount:
        out['decisions']={v.VarName:v.X for v in m.getVars()}
        out['validation']=m._full_constraint_validation
        out['business_validation']=validate(m,d,var)
        if not out['business_validation']['passed']: raise ValueError('Selected-model business validation failed')
    return out

def warm_start(m,d,v):
    m.update()
    for var in m.getVars():var.Start=0
    C,P,T=d['C'],d['P'],d['T'];block=P//C;available={g:1 for g in range(1,C+1)};plans=[];jobs={};used={}
    for k in sorted(range(len(d['SV'])),key=lambda k:d['SV'][k]['R_k']):
        g=min(available,key=lambda g:max(available[g],math.ceil(d['SV'][k]['R_k'])));start=max(available[g],math.ceil(d['SV'][k]['R_k']),1);b=(g-1)*block+1;at=start;works=[]
        if b+d['SV'][k]['H_k']-1>P: return
        for q in range(1,d['SV'][k]['H_k']+1):
            remaining=d['L_k_offset'][str(k)][str(q)]
            while remaining>0:
                while at<=T and not d['B_gj'][str(g)][str(at)]:at+=1
                if at>T:return
                workers=[i for i in range(1,d['I']+1) if d['A_ij'][str(i)][str(at)] and (at,i) not in used]
                if not workers:return
                operator=workers[0];used[at,operator]=1;work=min(remaining,18);remaining-=work
                works.append((at,b+q-1,operator,work));jobs[at,g]=(k,b+q-1,operator,work);at+=1
        end=at-1;available[g]=end+2;plans.append((k,g,b,start,end,works))
    for j in range(1,T+1):
        for g in range(1,C+1):
            if (j,g) in jobs:
                k,p,i,work=jobs[j,g];v['Q'][g,p,j].Start=1;v['X'][i,g,j].Start=1;v['omega'][j,g].Start=max(1,work/d['d']);v['theta'][j,g].Start=work;v['lam'][j,p,g].Start=work;v['mu'][k,p,j].Start=work
            else:p=(g-1)*block+1
            v['S'][g,p,j].Start=1
    for k,g,b,start,end,works in plans:
        v['pi'][k,b].Start=1;v['b'][k].Start=b;v['t'][k].Start=start;v['c'][k].Start=end+1;v['ab'][k,start].Start=1;v['ga'][k,end].Start=1
        for j in range(start,end+1):v['be'][k,j].Start=1
        for p in range(1,P+1):
            q=p-b+1;work=d['L_k_offset'][str(k)].get(str(q),0) if 1<=q<=d['SV'][k]['H_k'] else 0
            v['gam'][k,p].Start=work
            if work:
                v['sig'][k,p].Start=1
                for j in range(start,end+1):v['Z'][k,p,j].Start=1
            for j in range(1,T+1):v['delta'][k,p,j].Start=work-sum(qty for jj,pp,ii,qty in works if pp==p and jj<j)
        for l,gg,bb,ss,ee,ww in plans:
            if k!=l:
                if b+d['SV'][k]['H_k']<=bb:v['y'][k,l].Start=1
                elif b==bb and end<=ss-2:v['x'][k,l].Start=1
    m.update()
    maximum=0;name=''
    for row in m.getConstrs():
        e=m.getRow(row);lhs=sum(e.getCoeff(i)*e.getVar(i).Start for i in range(e.size()));res=abs(lhs-row.RHS) if row.Sense=='=' else max(0,lhs-row.RHS) if row.Sense=='<' else max(0,row.RHS-lhs)
        if res>maximum:maximum=res;name=row.ConstrName
    print('WARM_START_MAX_RESIDUAL',maximum,name,flush=True)

def validate(m,d,v):
    residuals=[]
    for row in m.getConstrs():
        lhs=m.getRow(row).getValue();residuals.append(abs(lhs-row.RHS) if row.Sense=='=' else max(0,lhs-row.RHS) if row.Sense=='<' else max(0,row.RHS-lhs))
    for var in m.getVars():
        residuals.extend([max(0,var.LB-var.X),max(0,var.X-var.UB)])
        if var.VType in ('I','B'):residuals.append(abs(var.X-round(var.X)))
    failures=[];ships=[]
    for k,ship in enumerate(d['SV']):
        b=round(v['b'][k].X);start=v['t'][k].X;end=v['c'][k].X
        if start<ship['R_k']-1e-5:failures.append('arrival')
        for q in range(1,ship['H_k']+1):
            p=b+q-1;actual=sum(v['mu'][k,p,j].X for j in range(1,d['T']+1))
            if actual<d['L_k_offset'][str(k)][str(q)]-1e-5:failures.append('bay_workload')
        ships.append({'vessel':k,'first_section':b,'last_section':b+ship['H_k']-1,'berthing':start,'departure':end,'workload':sum(d['L_k_offset'][str(k)].values())})
    for i,a in enumerate(ships):
        for b in ships[i+1:]:
            if max(a['first_section'],b['first_section'])<=min(a['last_section'],b['last_section']) and max(a['berthing'],b['berthing'])<min(a['departure'],b['departure'])-1e-5:failures.append('vessel_overlap')
    for j in range(1,d['T']+1):
        pos=[sum(p*v['S'][g,p,j].X for p in range(1,d['P']+1)) for g in range(1,d['C']+1)]
        if any(b<a+1-1e-5 for a,b in zip(pos,pos[1:])):failures.append('crane_crossing')
        for g in range(1,d['C']+1):
            workers=[i for i in range(1,d['I']+1) if v['X'][i,g,j].X>.5]
            rate=v['theta'][j,g].X
            if any(not d['A_ij'][str(i)][str(j)] for i in workers):failures.append('operator_rest')
            if rate>sum(d['E_i'][str(i)] for i in workers)+1e-5 or rate>v['omega'][j,g].X*d['d']+1e-5:failures.append('bottleneck_productivity')
    error=abs(sum(s['departure'] for s in ships)-m.ObjVal)
    return {'passed':max(residuals,default=0)<=1e-5 and not failures and error<=1e-5,'max_constraint_domain_violation':max(residuals,default=0),'objective_error':error,'business_failures':sorted(set(failures)),'ships':ships,'checked_rows':m.NumConstrs}
