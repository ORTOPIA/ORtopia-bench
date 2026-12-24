from api import *
from bisect import bisect_right
from fractions import Fraction as F
def run(z):
    n=14400
    cuts={l:set(range(120,n+1,120))-{l} for l in range(120,n,120)}
    for j,l,_ in z['intervals']:
        assert 1<=j<=7200 and 1<=l<7200 and j!=l
        for u in (2*l-1,2*l,2*l+1):
            if 0<u<n:cuts.setdefault(u,set()).update(i for i in range(2*j-5,2*j+6) if 0<i<=n and i!=u)
    cuts={l:sorted(x) for l,x in sorted(cuts.items())}

    N=x['mass_denominator']; eps=F(x['interval_halfwidth'])
    def quant(name):
        rows=[];u=F(0)
        for z,m in x[name]:
            l=max(F(0),F(z)-eps);r=F(z)+eps
            dv=F(m,N)
            assert not rows or rows[-1][3]<=l
            rows.append((u,u+dv,l,r))
            u+=dv
        assert u==1
        return rows
    X=quant('X');Y=quant('Y')
    def affine(q,u,rights):
        j=min(len(q)-1,bisect_right(rights,u))
        a,b,l,r=q[j];s=(r-l)/(b-a)
        return l-a*s,s
    def split(A,B,k):
        # U ~ uniform, V=U below cut k, 1+k-U above k. Split at every slope or jump.
        ra=[p[1] for p in A];rb=[p[1] for p in B]
        knots=sorted(set([0,k]+ra+[v if v<k else 1+k-v for v in rb]))
        for u,v in zip(knots,knots[1:]):
            if isinstance(k,float) and v-u<1e-14: continue
            m=(u+v)/2
            l,s=affine(A,m,ra)
            if m<k:r,t=affine(B,m,rb)
            else:
                r,t=affine(B,1+k-m,rb);r+=t*(1+k);t=-t
            z=l+r+(s+t)*u;w=l+r+(s+t)*v
            yield min(z,w),max(z,w),v-u
    def h(p):return 2*p*(1-p) if 2*p<=1 else 1-2*p*(1-p)
    def integral(p,q,d):
        if p>0.5>q:
            mid=(p*0+1)/2; cut=d*(p-mid)/(p-q)
            return integral(p,mid,cut)+integral(mid,q,d-cut)
        return d*(h(p)+4*h((p+q)/2)+h(q))/6
    def objective(A,B,k):
        zero=k*0
        changes=collections.defaultdict(lambda:[zero,zero])
        for z,w,m in split(A,B,k):
            if w-z <= 1.e-12 and isinstance(k,float) or z==w:
                changes[z][1]+=m
            else:
                f=m/(w-z);changes[z][0]+=f;changes[w][0]-=f
        surv=1+zero;last=den=val=zero
        for z,(d,atom) in sorted(changes.items()):
            end=surv-den*(z-last)
            val+=integral(surv,end,z-last)
            surv=end-atom;den+=d;last=z
        if isinstance(k,F):assert surv==den==0 and isinstance(val,F)
        return val
    def lower():
        # Convex minorant max(B p, tangents to the upper quadratic with q>=.708).
        # Every tangent lies below h on [0,.5] by the endpoint test and concavity.
        # Every integral of (survival-t)_+ is the lower (1-t) quantile integral,
        # superadditive by inf over events of measure (1-t).
        B=F(82842712,10**8)
        assert (B+2)**2<8
        def low(q,u):
            a=F(0)
            for v,w,l,r in q:
                if u<=v:break
                d=min(u,w)-v
                a+=d*(l+(r-l)*d/(2*(w-v)))
            return a
        lb=B*(low(X,1)+low(Y,1))
        oldm=B;oldc=0;told=0
        for j in range(708,1001):
            q=F(j,1000);m=4*q-2;c=1-2*q*q
            t=(oldc-c)/(m-oldm)
            assert 1>=t>told and c<=0
            lb+=(m-oldm)*(low(X,1-t)+low(Y,1-t))
            oldm,oldc,told=m,c,t
        # For z>=z0, P(X+Y>z)<=U=P(X>z0/2)+P(Y>z0/2).
        # If U<=1/2, residual h(p)-B*p >= (2-2U-B)p. The resulting 
        # nondecreasing step weights integrate to a convex payoff. Its minimum
        # occurs at countermonotone quantiles (rearrangement). Each step is a call.
        def tail(q,v):
            for a,b,l,r in q:
                if v<=l:return 1-a
                if v<r:return 1-a-(v-l)*(b-a)/(r-l)
            return F(0)
        contra=list(split(X,Y,F(0)))
        w=F(0);part=F(0)
        for j in range(math.ceil(100*(X[-1][-1]+Y[-1][-1]))+1):
            z=F(j,100)
            U=tail(X,z/2)+tail(Y,z/2)
            if U>0.5:continue
            nw=2-2*U-B
            assert nw>=w
            for l,r,m in contra:
                if r<=z:continue
                part+=(nw-w)*m*((l+r)/2-z if l>=z else (r-z)**2/(2*(r-l)))
            w=nw
        return lb+part,float(part)
    Xf,Yf=([[float(v) for v in row]for row in q] for q in (X,Y))
    best=math.inf
    for i in range(501):
        val=objective(Xf,Yf,i/500)
        if val<best:best=val;threshold=i/500
    for k in range(4):
        center=threshold
        for i in range(-20,21):
            cut=center+i*.0002*(.1**k)
            if 0<=cut<=1:
                val=objective(Xf,Yf,cut)
                if val<best:best=val;threshold=cut
    cut=F(round(threshold*10**8),10**8)
    exact=objective(X,Y,cut)
    lo,tail=lower()
    assert lo<=exact and abs(float(exact)-best)<1.e-7
    value=math.nextafter(float(exact),math.inf)
    lb=math.nextafter(float(lo),-math.inf)
    decisions=dict(coupling=dict(U='uniform on [0,1]',X='marginal quantile at U',Y='marginal quantile at V',
                    V='if U<cut then U else 1+cut-U',cut=str(cut)),
        marginal_proof='Identity on [0,cut) and a reflection of [cut,1] preserve Lebesgue measure. Each marginal is its clipped continuous mixture via its own quantile map.',
        objective_interval=[math.nextafter(float(exact),-math.inf),value],
        integral_proof=dict(method='Split U at every quantile breakpoint or preimage. On each piece X+Y is affine, giving either a uniform component or an atom. Integrate the quadratic exactly between component endpoints and any survival=1/2 crossing by Simpson, dropping atoms at endpoints.',exact_value=str(exact)))
    save('min',value,decisions,lb,False,'Continuous quantile shuffle, rational integral and convex minorant plus tail rearrangement lower bound',
        dict(cut=str(cut),tail_lower_addition=tail,globally_valid_lower_bound_exact=str(lo),exact_integral=True))


    # L_Z(u) denotes integrated lower quantiles. For every coupling these are
    # between comonotone and countermonotone values because of convex order.
    # Maximize a lower certificate from nonnegative multipliers on convexity
    # (2L_i <= L_{i-1}+L_{i+1}); no floating LP optimum is taken as a bound.
    import numpy as np
    from scipy.sparse import diags
    from scipy.optimize import linprog
    n=14400
    def integrals(rows):
        bins=[F(0)]*n
        for a,b,l,r in rows:
            for i in range(int(a*n),math.ceil(b*n)):
                u=max(a,F(i,n));v=min(b,F(i+1,n))
                bins[i]+=(v-u)*(l+(r-l)*(v+u-2*a)/(2*(b-a)))
        return bins
    ix=integrals(X);iy=integrals(Y)
    A=[F(0)]+list(itertools.accumulate(a+b for a,b in zip(ix,iy)))
    # Sorting conditional means of the countermonotone coupling on exact
    # equiprobable blocks gives upper bounds on its integrated lower quantiles.
    B=[F(0)]+list(itertools.accumulate(sorted(a+b for a,b in zip(ix,iy[::-1]))))
    assert all(a<=b for a,b in zip(A,B)) and A[-1]==B[-1]
    w=[abs(F(4*i+2,n)-2) for i in range(n)]
    c=[w[i-1]-w[i]for i in range(1,n)]+[w[-1]]
    mat=diags([-1.,2.,-1.],[0,1,2],shape=(n-1,n+1)).tocsr()[:,1:]
    res=linprog(np.array(c,float),A_ub=mat,b_ub=np.zeros(n-1),bounds=np.array(list(zip(A[1:],B[1:])),float),
        method='highs-ipm',options=dict(threads=1,dual_feasibility_tolerance=1.e-9,primal_feasibility_tolerance=1.e-9))
    assert res.success,res.message
    scale=10**13
    z=[0]+[max(0,round(-float(v)*scale))for v in res.ineqlin.marginals]+[0,0]
    linear=[c[i-1]+F(2*z[i]-z[i-1]-z[i+1],scale) for i in range(1,n+1)]
    # On a cell the weight w=|4u-2| varies by 4/n. The midpoint-weight
    # lower error is bounded by the quantile variation/n^2 (covariance
    # inequality), telescoping to (max X+max Y)/n^2 over the grid.
    lo2=sum(r*(A[i] if r>=0 else B[i]) for i,r in enumerate(linear,1))-(X[-1][3]+Y[-1][3])/(n*n)
    print('quantile convex-order lower',float(lo2),flush=True)
    assert lo2<=exact
    if lo2>lo:
        penalty=dict(n=n,scale=scale,convexity=z[1:-2],value=str(lo2))
        write(OUT/'pl_0532_quantile.json',dump(penalty))
        save('min',value,decisions,math.nextafter(float(lo2),-math.inf),False,
             'Continuous rational integral, convex-order restrictions and certified integrated-quantile LP lower bound',
             dict(cut=str(cut),tail_lower_addition=tail,globally_valid_lower_bound_exact=str(lo),
             quantile_lower=str(lo2),quantile_certificate='pl_0532_quantile.json',exact_integral=True))

    # For every lower cut i, condition on the (n-i)/n largest sums. The
    # conditional X and Y are stochastically dominated by the corresponding
    # upper marginal tails. Countermonotone pairing maximizes lower quantile
    # integrals among sums with those tails. Sorting block means gives an upper
    # certificate on L(j/n)-L(i/n). Conversely the bottom j/n event gives a
    # lower certificate from the largest block means of its countermonotone sum.
    from scipy.sparse import coo_matrix,vstack
    for step in [1]:
        if left()<440:break
        rows=[];cols=[];data=[];sides=[];pairs=[]
        for l,selected in cuts.items():
            if left()<240:break
            selected=set(selected)
            accum=F(0)
            for j,dx in enumerate(sorted(a+b for a,b in zip(ix[l:],iy[l:][::-1])),l+1):
                accum+=dx
                if j not in selected:continue
                r=len(sides)
                rows.extend([r,r]);cols.extend([j-1,l-1]);data.extend([1,-1])
                sides.append(accum);pairs.append((j,l))
            accum=F(0)
            for j,dx in enumerate(sorted((a+b for a,b in zip(ix[:l],iy[:l][::-1])),reverse=True),1):
                accum+=dx
                if l-j not in selected:continue
                r=len(sides)
                rows.extend([r,r]);cols.extend([l-j-1,l-1]);data.extend([1,-1])
                sides.append(-accum);pairs.append((l-j,l))
        if not sides or left()<180:break
        tailmat=coo_matrix((data,(rows,cols)),shape=(len(sides),n))
        res=linprog(np.array(c,float),A_ub=vstack([mat,tailmat]),b_ub=np.r_[np.zeros(n-1),np.array(sides,float)],bounds=np.array(list(zip(A[1:],B[1:])),float),
            method='highs-ipm',options=dict(threads=1,dual_feasibility_tolerance=1.e-9,primal_feasibility_tolerance=1.e-9,time_limit=max(3,left()-180)))
        if not res.success:break
        z=[0]+[max(0,round(-float(v)*scale))for v in res.ineqlin.marginals[:n-1]]+[0,0]
        linear=[c[i-1]+F(2*z[i]-z[i-1]-z[i+1],scale) for i in range(1,n+1)]
        const=F(0);mult=[]
        for (j,l),s,v in zip(pairs,sides,res.ineqlin.marginals[n-1:]):
            coeff=max(0,round(-float(v)*scale))
            if coeff:
                t=F(coeff,scale)
                mult.append([j,l,coeff]);linear[j-1]+=t;linear[l-1]-=t
                const-=s*t
        lo3=const+sum(r*(A[i] if r>=0 else B[i]) for i,r in enumerate(linear,1))-(X[-1][3]+Y[-1][3])/(n*n)
        print('quantile interval convex-order lower',step,float(lo3),len(mult),flush=True)
        assert lo3<=exact
        if lo3>lo2:
            lo2=lo3
            penalty=dict(n=n,scale=scale,convexity=z[1:-2],intervals=mult,value=str(lo2))
            write(OUT/'pl_0532_intervals.json',dump(penalty))
            save('min',value,decisions,math.nextafter(float(lo2),-math.inf),False,
                 'Continuous rational integral and conditional tail quantile dual lower bound',
                 dict(cut=str(cut),tail_lower_addition=tail,globally_valid_lower_bound_exact=str(lo),
                 quantile_lower=str(lo2),quantile_certificate='pl_0532_intervals.json',exact_integral=True))

