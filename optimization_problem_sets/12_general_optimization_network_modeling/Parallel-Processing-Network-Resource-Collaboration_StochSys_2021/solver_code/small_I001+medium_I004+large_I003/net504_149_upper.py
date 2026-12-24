"""P0504: independent nonadjacent priority forks and service interchanges.

Exact adjacent two-level scheduling groups; at isolated
groups allow parents and the surviving child to arrive during an
interchange. All credits are lower estimates of savings from the
analytic ancestor-priority cost. See net504_149_upper_proof.md.
"""
import os,json,hashlib,math,sys,time
from pathlib import Path
import numpy as np
from numba import njit

def occupancy(lam,mu,eta,q):
    z=lam+mu+eta
    t=2/(z+math.sqrt(z*z-4*lam*mu))
    a=lam*t;b=mu*t
    return a/(1-a)+sum(1-b**k for k in range(1,q+1))

def reward(a,mu,eta,i,b,h,maxp):
    R=a[0]+a[i]+2*mu;U=a[0]+a[i]+mu
    edges=np.linspace(0.,22./R,25001)
    l=edges[:-1];r=edges[1:]
    c=np.log1p(b/h*np.expm1(eta*l))/eta*(1.-1.e-10)
    def integral(q):return np.exp(-q*l)*(-np.expm1(-q*(r-l)))/q
    def race(t):return -np.expm1(-t*c)/t
    f=integral(R);d=integral(R+eta);k=race(U+eta)
    improvement=mu**2*(b*(f-d)*k-h*d*(race(U)-k))
    alpha=mu*k
    assert 0<=alpha.min()<=alpha.max()<1
    v=[0.]
    for _ in range(maxp):
        v.append(v[-1]+max(0.,float(improvement.sum())-1.e-12))
        improvement*=alpha
    return np.array(v)*((R+eta)/(a.sum()+2*mu+eta))

@njit
def iterate(a,mu,eta,coef,z,bx,by,init,dims,passes):
    # All successors outside the box have zero continuation credit.
    # Gauss-Seidel updates start at zero so finite passes are lower bounds.
    na,np_,nx,ny=dims
    v=np.zeros((na+1,np_+1,nx+1,ny+1))
    R=a.sum()+2*mu+eta
    old=0.
    for rep in range(passes):
        for i in range(na):
            for j in range(np_):
                for x in range(nx):
                    xm=max(0,x-1)
                    for y in range(ny):
                        t=(a[0]*v[i+1,j,x,y]+a[1]*v[i,j+1,x,y]+
                           a[2]*v[i,j,x+1,y]+a[3]*v[i,j,x,y+1])
                        if i:
                            t+=mu*(v[i-1,j,x,y]+v[i,j,x,y])
                        elif j and not (x and y):
                            t+=mu*(v[i,j-1,x,y]+v[i,j,x,y])
                        else:
                            t+=mu*(v[i,j,xm,y]+v[i,j,x,max(0,y-1)])
                            if j:
                                t+=coef*mu*z[j]
                                if x==1:t+=R*bx[j]
                                if y==1:t+=R*by[j]
                        v[i,j,x,y]=t/R
        ans=v[init[0],init[1],init[2],init[3]]
        if rep%12==11:
            if rep>80 and ans-old<1.e-10:break
            old=ans
    return ans,rep+1

@njit
def adjacent(a,mu,eta,c1,c2,z1,z2,init,dims,passes):
    na,nu,np_,ns,nx,ny=dims
    v=np.zeros((na+1,nu+1,np_+1,ns+1,nx+1,ny+1))
    R=a.sum()+eta
    old=0.
    for rep in range(passes):
        for i in range(na):
            for u in range(nu):
                for j in range(np_):
                    for s in range(ns):
                        sm=max(0,s-1)
                        for x in range(nx):
                            xm=max(0,x-1)
                            for y in range(ny):
                                t=(a[0]*v[i+1,u,j,s,x,y]+a[1]*v[i,u+1,j,s,x,y]+a[2]*v[i,u,j+1,s,x,y]+a[3]*v[i,u,j,s+1,x,y]+a[4]*v[i,u,j,s,x+1,y]+a[5]*v[i,u,j,s,x,y+1])
                                den=R
                                if i:
                                    t+=mu*v[i-1,u,j,s,x,y]
                                    den+=mu
                                elif u and not (s and (j or (x and y))):
                                    t+=mu*v[i,u-1,j,s,x,y]
                                    den+=mu
                                else:
                                    if s:
                                        t+=mu*(v[i,u,j,sm,x,y]+c1*z1[u])
                                        den+=mu
                                    if j and not (x and y):
                                        t+=mu*v[i,u,j-1,s,x,y]
                                        den+=mu
                                    else:
                                        if x:
                                            t+=mu*v[i,u,j,s,xm,y]
                                            den+=mu
                                        if y:
                                            t+=mu*v[i,u,j,s,x,max(0,y-1)]
                                            den+=mu
                                        t+=mu*c2*z2[u+j]
                                v[i,u,j,s,x,y]=t/den
        ans=v[init[0],init[1],init[2],init[3],init[4],init[5]]
        if rep%12==11:
            if rep>65 and ans-old<2.e-8:break
            old=ans
    return ans,rep+1

def forks(d,deadline,cap=23,passes=1200):
    p=d['base_instance']['parameters'];r=p['system_index'];mu=2.
    h=np.asarray(p['holding_cost'])*d['holding_multipliers']
    lam=np.array([v['a']+v['c']/r for v in p['arrival_rate_family']])
    assert all(v['b']==0 for v in p['arrival_rate_family']) and lam.min()>0
    assert all(v==dict(kind='exponential',mean=.5)for v in p['service_laws'])
    assert all(v==dict(kind='exponential',mean=1)for v in p['base_interarrival_laws'])
    atom,=p['initial_queue_law']['atoms'];assert atom['probability']==1.
    q=np.floor(np.array(atom['limit'])*r).astype(int)+atom['offset']
    delta=p['discount_rate'];eta=delta/r**2;div=r*delta*d['physical_clock_multiplier']
    cols=[set(np.flatnonzero(v)) for v in np.array(p['incidence']).T]
    assert all(i==j or a<b or b<a or a.isdisjoint(b) for i,a in enumerate(cols) for j,b in enumerate(cols))
    root=next(i for i,x in enumerate(cols) if all(y<=x for y in cols))
    children=[[j for j,y in enumerate(cols) if y<x and not any(y<z<x for z in cols)]for x in cols]
    one,pairs={
        3:([0],[]),
        13:([3],[(0,6)]),
        31:([0],[(2,3),(17,18),(9,10),(24,25)])
    }[len(cols)]
    selected=one+[j for pair in pairs for j in pair]
    assert len(set(selected))==len(selected)
    assert set((i,j)for i in selected for j in children[i]if j in selected)==set(pairs)
    assert all(len(c)==2 and cols[c[0]]|cols[c[1]]==cols[i] for i,c in enumerate(children) if c)
    gain=np.zeros(len(cols));trials=[];base=0.;cache={}
    for i,c in enumerate(cols):
        anc=[j for j,t in enumerate(cols) if t>c]
        def val(ids):return occupancy(lam[ids].sum(),mu,eta,int(q[ids].sum()))
        base+=h[i]*(val(anc+[i])-val(anc))
        if i not in one:continue
        j,k=children[i];assert cols[j]|cols[k]==c
        coeff=h[j]+h[k]-h[i]
        assert coeff>=0 and time.time()<deadline
        a=np.array([lam[anc].sum(),lam[i],lam[j],lam[k]])
        init=(int(q[anc].sum()),int(q[i]),int(q[j]),int(q[k]))
        dims=(cap+1 if anc else 1,)+(cap+1,)*3
        assert all(x<y for x,y in zip(init,dims))
        key=tuple(a),init,(h[i],h[j],h[k])
        if key not in cache:
            w=sum(a[:2])+mu+eta
            b=2*mu/(w+math.sqrt(w*w-4*sum(a[:2])*mu))
            z=1-b**np.arange(cap+1)
            bx=reward(a,mu,eta,2,h[i],h[j],cap)
            by=reward(a,mu,eta,3,h[i],h[k],cap)
            cache[key]=iterate(a,mu,eta,coeff,z,bx,by,init,dims,passes)
        v,it=cache[key]
        gain[i]=max(v-5.e-8,0.)
        trials.append(dict(node=i,children=[j,k],credit=float(gain[i]/div),box=dims,passes=it))
    for i,j in pairs:
        assert time.time()<deadline
        anc=[l for l,t in enumerate(cols) if t>cols[i]]
        k,=set(children[i])-{j}
        ids=[i,j,k]+children[j]
        a=np.array([lam[anc].sum()]+list(lam[ids]))
        init=tuple(map(int,[q[anc].sum()]+list(q[ids])))
        dims=(21,17,15,15,15,15) if anc else (1,23,22,22,21,21)
        assert all(x<y for x,y in zip(init,dims))
        def z(rate):
            w=rate+mu+eta
            b=2*mu/(w+math.sqrt(w*w-4*rate*mu))
            return 1-b**np.arange(sum(dims[1:3]))
        c1,c2=sum(h[children[i]])-h[i],sum(h[children[j]])-h[j]
        assert min(c1,c2)>0
        key=tuple(a),init,c1,c2,dims
        if key not in cache:
            cache[key]=adjacent(a,mu,eta,c1,c2,z(sum(a[:2])),z(sum(a[:3])),init,dims,900)
        u,it=cache[key]
        gain[i]=max(u-5.e-8,0.)
        trials.append(dict(node=i,partner=j,credit=float(gain[i]/div),box=dims,passes=it))
    credit=float(sum(gain))
    return dict(upper_bound=(base-credit)/div+2.e-6,ancestor_priority=base/div,
                selected=selected,groups=pairs,credits=trials,method='Adjacent two-level priority groups and extended isolated-fork service interchanges')

def solve(n,d,a,out,deadline):
    assert n.startswith('P0504-')and not n.endswith('real')
    cap=50 if n.endswith('small') else 38
    res=forks(d,deadline,cap=cap)
    (Path(out)/'net504_149_upper_certificate.json').write_text(json.dumps(res,allow_nan=False))
    return res

if __name__=='__main__':
    n,fi,fo,seconds=sys.argv[1:]
    src=Path(fi);sha=hashlib.sha256(src.read_bytes()).hexdigest()
    assert json.loads((Path(os.environ['OR_ROOT'])/'jobs.json').read_bytes())[n]['sha']==[sha,None]
    res=solve(n,json.loads(src.read_bytes()),{},Path(fo).parent,time.time()+float(seconds))
    res.update(instance_sha256=sha,case_key=n)
    Path(fo).write_text(json.dumps(res,allow_nan=False))
    print(n,res,flush=True)



