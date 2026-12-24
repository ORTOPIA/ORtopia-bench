"""Construct the single-period ADP-2 coefficients from the archived sufficient statistics."""
import gzip, math, json
from collections import Counter, defaultdict
from pathlib import Path

ROOT=Path(__file__).resolve().parent
S=10**6

def reach_bounds(n,k):
    # Enclose (1-1/n)^k using integer interval arithmetic at 36 decimal places.
    precision=10**36
    x=(n-1)*precision//n
    y=-(-(n-1)*precision//n)
    low=high=precision
    while k:
        if k&1:
            low=low*x//precision
            high=(high*y+precision-1)//precision
        x=x*x//precision
        y=(y*y+precision-1)//precision
        k//=2
    return n*(precision-high)*S//precision,(n*(precision-low)*S+precision-1)//precision

def gamma(size):
    return min(size, math.isqrt(3*size-1)+1)

def parameters():
    with gzip.open(ROOT/'observations.json.gz','rt') as f:data=json.load(f)
    segments=data['segments']; raw=data['pairs']
    totals=Counter(); by_segment=Counter()
    for v,c,a,b,cost in raw:
        totals[c]+=a+b
        by_segment[v]+=a+b
    rank=sorted(totals,key=lambda c:(-totals[c],c))
    gj=rank[::4]; gset=set(gj); sw=[c for c in rank if c not in gset]
    spot={c:[] for c in sw}; guaranteed={c:[] for c in gj}
    coef=[]; demand=Counter();reach=Counter();budget=Counter()
    reaches=[]
    for _,_,a,b,n in segments:
        lo,hi=sorted((a,b)); l0,l1=reach_bounds(n,lo);h0,h1=reach_bounds(n,hi)
        reaches.append((l0,l1,(l0+h0)//2,(l1+h1+1)//2))
    # Plan parameters use integer microunits. Round each conservative baseline
    # contribution down before summing; keep the rule exactly reproducible.
    for idx,(v,c,a,b,cost) in enumerate(raw):
        _,_,s,t,n=segments[v]; low,high=sorted((s,t))
        count=a+b; units=by_segment[v]
        # Average publisher-side revenue proxy in units of 10^-4 transformed cost.
        # An exact 10 microunit price tick keeps half-width products integral.
        e=10*((2*cost+count)//(2*count))
        assert cost>=0
        coef.append((v,c,low,high,e,tuple(reaches[v]),count,units))
        if c in gset:
            guaranteed[c].append(idx)
            demand[c]+=low*count*S//units
            reach[c]+=reaches[v][0]*count//units
        else:
            spot[c].append(idx)
            budget[c]+=e*count
    for j,c in enumerate(gj):
        # Alternating terms model delivery-led and reach-led requests.
        demand[c]=demand[c]*(80 if j%2==0 else 55)//100
        reach[c]=reach[c]*(55 if j%2==0 else 80)//100
    for c in sw:budget[c]=budget[c]*115//200
    return segments,coef,guaranteed,spot,demand,reach,budget

def native(outer=False):
    segments,E,J,W,D,R,B=parameters()
    obj=[]; box=[]; names=[]
    def col(name,upper,cost=0):
        idx=len(box);box.append(max(0,int(upper)));obj.append(cost);names.append(name);return idx
    def upper(k):return (k+S-1)//S
    V=len(segments)
    byv=[[] for _ in range(V)]
    for i,z in enumerate(E):byv[z[0]].append(i)
    p=[col(('p',i),1) for i in range(len(E))]
    m={i:col(('m',i),upper(E[i][4]*(E[i][3]-E[i][2])//2)) for c in W for i in W[c]}
    x=col(('x',),max(sum(box[m[i]] for i in es if i in m) for es in byv),-gamma(V))
    h={c:col(('h',c),upper(B[c]),1) for c in W}
    md={i:col(('md',i),(E[i][3]-E[i][2]+1)//2) for c in J for i in J[c]}
    mr={i:col(('mr',i),upper(E[i][5][3])) for c in J for i in J[c]}
    hd={c:col(('hd',c),max(box[md[i]] for i in J[c])) for c in J}
    hr={c:col(('hr',c),max(box[mr[i]] for i in J[c])) for c in J}
    def rows():
        for es in byv:yield 11,0,[(x,-S)]+[(m[i],S) for i in es if i in m]
        for c,es in W.items():
            yield 12,0,[(h[c],S)]+[(m[i],-S) for i in es]+[(p[i],-E[i][2]*E[i][4]) for i in es]
            for i in es:yield 13,0,[(m[i],S),(p[i],-E[i][4]*(E[i][3]-E[i][2])//2)]
            yield 14,B[c],[(h[c],S)]
        for c,es in J.items():
            g=gamma(len(es))
            yield 15,-D[c],[(hd[c],g*S)]+[(md[i],S) for i in es]+[(p[i],-(E[i][2]+E[i][3])*S//2) for i in es]
            for i in es:yield 16,0,[(hd[c],-S),(md[i],-S),(p[i],(E[i][3]-E[i][2])*S//2)]
            yield 17,-R[c],[(hr[c],g*S)]+[(mr[i],-S) for i in es]
            for i in es:
                lo=E[i][5][int(outer)];mean=E[i][5][2+int(outer)]
                yield 18,0,[(hr[c],-S),(mr[i],S),(p[i],-lo)]
                yield 19,0,[(mr[i],S),(p[i],-mean)]
        for es in byv:yield 20,S,[(p[i],S) for i in es]
    return names,obj,box,rows
