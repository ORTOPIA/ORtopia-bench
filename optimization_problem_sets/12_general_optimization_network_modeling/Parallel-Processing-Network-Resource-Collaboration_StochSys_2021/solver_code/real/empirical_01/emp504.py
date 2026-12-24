"""Single shared server, two Markov classes. Exponential-horizon deficit
probabilities and a feasible clairvoyant interchange policy."""
import numpy as np
from scipy.integrate import quad

def go(c):
    assert c['initial']==[0,0] and c['incidence_matrix']==[[1,1]] and c['holding_cost']==[1,2]
    mu=c['mu_per_minute'][0]
    assert c['mu_per_minute'][1]==mu and c['r']==1
    lam=c['actual_load']*mu
    delta=c['discount_per_min']
    p=c['class_mix']
    a,b=lam*p,lam*(1-p)
    R=lam+delta
    def tail(l):
        return 2*l/(l+mu+delta+np.sqrt((l+mu+delta)**2-4*l*mu))
    # At an independent Exp(delta) horizon, scan arrivals backwards.
    # For candidate queues (i,j) discard the latest i PS and j NE jobs.
    # All earlier jobs must have been completed. Their remaining service
    # requirements over each release-time suffix cannot exceed its length.
    # In reverse this is survival of a process accumulating unit slack,
    # with Exp(mu) downward jumps, killed independently at rate delta.
    # For state q, active arrival rate A and given slack x, failure g
    # solves g'=R*g-sum_drop l*g_previous-A*(exp(-mu*x)+g*Exp(mu)).
    # g is a mixture of exponentials. Dropping a job decreases q by 1.
    def rate(active):
        return .5*(mu-R+np.sqrt((mu-R)**2+4*mu*(R-active)))
    roots=np.array([rate(lam),rate(b),rate(a)])
    weights=mu/(mu-roots)
    E=180
    C=np.zeros((E+1,E+1,3))
    C[0,0,0]=1/weights[0]
    for i in range(E+1):
        for j in range(E+1):
            if i+j==0:continue
            numer=(a*C[i-1,j] if i else 0)+(b*C[i,j-1] if j else 0)
            if i and j:
                C[i,j]=numer/(R+roots)
            else:
                k,act=(1,b) if i else (2,a)
                C[i,j,0]=numer[0]/(R+roots[0]-act*weights[0])
                C[i,j,k]=(1-C[i,j,0]*weights[0])/weights[k]
    g=C.sum(2)
    # P(queue cost < k) <= union of suffix feasibility events.
    # Adjacent intersections contain the event for their coordinatewise
    # minimum. Subtract this overlap in the union bound.
    lost=[]
    for k in range(1,E+1):
        points=[(k-1-2*j,j) for j in range(1+(k-1)//2)]
        q=sum(g[i,j]for i,j in points)-sum(g[i,j-1] for i,j in points[1:])
        # The feasible cost triangle is contained in the
        # coordinate rectangle; take the better of both relaxations.
        q=max(q,g[k-1,(k-1)//2],tail(a)**k,tail(b)**((k+1)//2))
        lost.append(float(max(0.,q)))
    assert max(lost)<=1+1.e-7 and abs(g[0,0]-tail(lam))<1.e-10
    lower=max(sum(lost),tail(a)/(1-tail(a))+2*tail(b)/(1-tail(b)))/delta
    # Start from preemptive NE-priority. At an NE arrival finding
    # PS active, compare serving the two heads in reverse order only
    # when no later NE arrives before both would finish. Later PS are
    # behind the first head. The timelines rejoin with identical state
    # at the two-job completion. Such changes are disjoint.
    priority=(tail(lam)/(1-tail(lam))+tail(b)/(1-tail(b)))/delta
    alpha=(mu+b)/delta
    ix=quad(lambda x:x**alpha*(x/(2-x))**alpha,0,1,epsabs=1.e-13)[0]
    gain=(mu/delta)**2*ix/(alpha*(alpha+1))
    improvement=b/delta**2*(tail(lam)-tail(b))*gain
    # The arrival sees an independent PS residual, an NE service and
    # future NE arrivals. In x=exp(-delta*PS), y=exp(-delta*NE) units
    # the gain before /delta is (x-2*y+x*y)^+ on a quiet NE interval,
    # with weighted density (mu/delta)^2 (xy)^(alpha-1). Integrate y first.
    # Uniformize the unmodified priority system and stop at Exp(delta).
    # Drop paths leaving the box, and the uncomputed tail. Every omitted
    # probability is nonnegative. Only exact singleton NE states count.
    P=np.zeros((81,81));P[0,0]=1.;single=0.
    rate0=delta+lam+mu
    for _ in range(1200):
        single+=P[0,1]*delta/rate0
        Q=np.zeros_like(P)
        Q[1:,:]+=P[:-1,:]*a
        Q[:,1:]+=P[:,:-1]*b
        Q[:,:-1]+=P[:,1:]*mu
        Q[:-1,0]+=P[1:,0]*mu
        Q[0,0]+=P[0,0]*mu
        P=Q/rate0
    single=max(0.,single-1.e-10)
    assert single>=(1-tail(lam))*b/rate0-1.e-9
    reverse=a/delta**2*single*gain
    improvement+=max(0.,reverse-1.e-10)
    return dict(lower_bound=float(lower-1.e-7),upper_bound=float(priority-improvement+1.e-7),
        method='reverse-time FIFO suffix deficit probabilities and disjoint two-head clairvoyant interchanges at arrivals of either class when the complementary queue is empty')
