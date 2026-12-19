"""P0465 registered large-instance feasibility checks."""

from fractions import Fraction as Q
from functools import lru_cache
from stockprice_receipt import require

def verify_policy(d,p):
    eta=list(map(Q,d['demand_coefficients']));half=Q(d['noise_halfwidth']);offset=list(map(Q,d['noise_centers']));w=d['noise_weights'];W=sum(w)
    jumps=list(zip(map(Q,d['holding_breaks']),map(Q,d['holding_slope_jumps'])));b0=Q(d['holding_base']);left=Q(d['holding_left_slope'])
    c=Q(d['unit_order']);k=Q(d['fixed_order']);L=p['length'];Y=[Q(g,1024) for g in p['target']];px=[[Q(v,1024) for v in row] for row in p['prices']]
    threshold=Q(p['cut'],1024);T=d['periods'];min_d=Q(d['public_demand_range'][0])
    require(len(Y)==len(px)==2 and all(len(row)==L and all(0<=v<=1 for v in row) for row in px) and 1<=L<=8)
    require(min(Y)>Q(d['initial_stock']) and max(Y)-min(Y)<L*min_d)
    a,b,e=eta
    require(min_d<=a-b-e+min(offset)-half and 0<min_d and b>0 and e>0 and W>0 and sum(m*z for m,z in zip(w,offset))==0)
    @lru_cache(maxsize=None)
    def primitive(n,r,x):
        # Independently integrate a positive-part power, one continuous shock at a time.
        if n==0:return max(0,x)**r
        return sum(m*(primitive(n-1,r+1,x-z+half)-primitive(n-1,r+1,x-z-half)) for m,z in zip(w,offset))/(2*half*(r+1)*W)
    def block(s,length):
        ex=Y[s];g=-k;last=None
        for i,v in enumerate(px[s][:length],1):
            D=a-v*(b+e*v);ex-=D
            H=b0+left*ex+sum(j*(primitive(i,1,ex-t)-max(-t,0)) for t,j in jumps)
            g+=(v-c)*D-H;last=D
        right=last-threshold
        high=sum((m*(max(0,right+z+half)-max(0,right+z-half)) for m,z in zip(w,offset)),Q(0))/(2*half*W)
        return g,ex,high
    J,R=divmod(T-1,L);R+=1
    full=[block(s,L) for s in range(2)];final=[block(s,R) for s in range(2)]
    B=1<<130
    def point(x):
        x=Q(x)*B;return (x.numerator//x.denominator,-((-x.numerator)//x.denominator))
    def mm(u,v):
        rows=[]
        for row in u:
            rr=[]
            for col in zip(*v):
                mins=maxs=0
                for y,z in zip(row,col):
                    t=(y[0]*z[0],y[1]*z[0],y[0]*z[1],y[1]*z[1]);mins+=min(t);maxs+=max(t)
                rr.append((mins//B,-((-maxs)//B)))
            rows.append(rr)
        return rows
    M=[[point(1-q),point(q),point(g)] for g,x,q in full]+[[point(0),point(0),point(1)]]
    state=[[point(1),point(0),point(c*Q(d['initial_stock']))]]
    n=J
    while n:
        if n%2:state=mm(state,M)
        n//=2
        if n:M=mm(M,M)
    terminal=[[point(g-c*x)] for g,x,z in final]+[[point(1)]];v=mm(state,terminal)[0][0]
    return (Q(v[0],B*T),Q(v[1],B*T)),dict(full_cycles_before_terminal=J,terminal_periods=R,verified_orders=J+1,verified_no_order_periods=T-J-1,
        feedback_signal_probabilities=[str(z[2]) for z in full],continuous_support_components=len(offset),admissible_information='Last announced price and observed demand only.')
