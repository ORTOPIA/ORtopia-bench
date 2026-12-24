from frozen import *
start=time.monotonic()
pid='P0455'
d,a,m=data(pid)
A=m.forecast(a);P=a['probability'];c=F(d['cost']);xi=F(d['xi']);B=F(d['budget'])
assert P.min()>0 and A.min()>c
lo=float(c);hi=float(A.max())
for _ in range(54):
    t=(lo+hi)/2
    if P@np.maximum(A*A-t*t,0)>float(8*B*xi):lo=t
    else:hi=t
S=1<<104
def dy(x):
    n,u=float(x).as_integer_ratio()
    assert S%u==0
    return n*(S//u)
# A positive t with exactly this active set determines the unique payment root.
active=A>hi
w=np.minimum(A,(A+(hi+2.e-12))/2)
assert w.min()>=0 and np.all(w<=A)
M=Q=H=C=R=0
for p,z,v in zip(P[active],A[active],w[active]):
    p,z,v=dy(p),dy(z),dy(v)
    M+=p;Q+=p*z;H+=p*z*z
    C+=p*(z-v);R+=p*v*(z-v)
m0,m1,m2=F(M,S),F(Q,S*S),F(H,S**3)
r=(m2-8*B*xi)/m0
assert max(c,F(float(A[~active].max())))**2 < r < F(float(A[active].min()))**2
assert np.array_equal(A[~active],w[~active])
G=1<<160
root=math.isqrt((r.numerator*G*G)//r.denominator)
tl=F(root,G);tu=F(root+1,G)
assert tl*tl<=r<=tu*tu
profit=lambda t:B-c*(m1-m0*t)/(4*xi)
l=profit(tl);u=profit(tu)
budget=F(R,S**3)/(2*xi)
primal=budget-c*F(C,S*S)/(2*xi)
assert budget<=B and 0<=u-primal<F(1,10**10)
sol=dict(price=w,quantity=(A-w)/(2*d['xi']),multiplier=np.array(0.),expected_spend=np.array(float(budget)))
write(pid,dict(method='Exact active-set radical and global concave support certificate',threshold_squared=str(r),threshold_bracket=[str(tl),str(tu)],active_count=int(active.sum()),sum_probability=str(m0),first_moment=str(m1),second_moment=str(m2),price_exact_bill=str(budget),price_exact_profit=str(primal),price_policy_loss_at_most=math.nextafter(float(u-primal),math.inf),optimum_exact_bracket=[str(l),str(u)],lower=math.nextafter(float(l),-math.inf),upper=math.nextafter(float(u),math.inf),seconds=time.monotonic()-start),sol)
