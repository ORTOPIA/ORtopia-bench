from frozen import *
started=time.monotonic()
pid='P0446'
d,a,m=data(pid)
idx,ti,prod,state,child,parent=m.graph(a)
D=1<<96;R=1<<53
def exact(x):
    num,den=float(x).as_integer_ratio()
    assert D%den==0
    return num*(D//den)
L=[0]*idx.shape[1];U=L[:]
f=np.zeros(len(state),dtype='f8')
cut=np.searchsorted(ti,np.arange(len(idx)+1))
for t in reversed(range(len(idx))):
    P=list(map(exact,a['prob'][t]))
    H=list(map(exact,a['hi'][t]))
    W=[u-exact(l) for u,l in zip(H,a['lo'][t])]
    assert sum(P)<=D and min(P)>0 and min(W)>0
    lower=L[:];upper=U[:]
    for k in range(cut[t],cut[t+1]):
        i,j,h=int(state[k]),int(child[k]),int(prod[k])
        x=H[h]+L[j]-L[i];y=H[h]+U[j]-U[i];p=P[h];w=W[h]
        v=min(R,max(0,(2*R*x+w)//(2*w)))
        f[k]=v/R
        lower[i]+=p*v*(2*R*x-w*v)//(2*R*R*D)
        if y>0:
            if y>=w:upper[i]+=-(-(p*(2*y-w))//(2*D))
            else:upper[i]+=-(-(p*y*y)//(2*D*w))
    assert all(l<=u for l,u in zip(lower,upper))
    L,U=lower,upper
known=m.verify_optimal(d,a)
assert abs(known-L[-1]/D)<1e-10 and U[-1]-L[-1]<1000
sol=dict(acceptance_fraction=f)
assert abs(m.verify(d,a,sol)['objective']-known)<1e-10
down=lambda y:math.nextafter(y,-math.inf)
up=lambda y:math.nextafter(y,math.inf)
write(pid,dict(method='Exact continuous Bellman equations with integer outward rounding, dyadic feasible policy',horizon=len(idx),nodes=int(idx.max()+1),edges=len(state),scale=D,lower_numerator=L[-1],upper_numerator=U[-1],policy_denominator=R,lower=down(L[-1]/D),upper=up(U[-1]/D),analytic_DP=known,policy_loss_upper=up((U[-1]-L[-1])/D),seconds=time.monotonic()-started),sol)
