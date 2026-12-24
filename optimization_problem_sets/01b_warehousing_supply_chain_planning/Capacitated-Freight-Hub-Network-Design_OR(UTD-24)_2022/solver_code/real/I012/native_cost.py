"""Exact native costs and sparse witnesses, with zero defaults for omitted variables."""
M=1000000;COST_SCALE=5000000000000
def prepare(p):
    w=p['OD'];O=list(map(sum,w));I=list(map(sum,zip(*w)));return O,I
def piece(t):
    return min((m*t+5*b*M,s) for s,(m,b) in enumerate(zip([5,4,3,2],[0,10,30,70])))
def assess(p,a,witness=False):
    n=p['n'];W=p['OD'];D=p['distance'];O,I=prepare(p)
    H=sorted(set(a))
    if any(a[k]!=k or sum(O[i] for i in range(n) if a[i]==k)>p['origin_flow_capacity_micro'][k] for k in H):return None
    vol={(k,l):0 for k in H for l in H}; by={}
    for i,src in enumerate(a):
        for j,dst in enumerate(a):
            q=W[i][j];vol[src,dst]+=q
            if witness: by[i,src,dst]=by.get((i,src,dst),0)+q
    z={(k,l):piece(v)[1] if k!=l else 0 for (k,l),v in vol.items()}
    value=sum(p['opening_cost_micro'][k] for k in H)*5*M
    value+=sum(5*D[i][a[i]]*(3*O[i]+2*I[i]) for i in range(n))
    value+=sum(D[k][l]*piece(v)[0] for (k,l),v in vol.items() if k!=l)
    if not witness:return value
    return dict(assignment=a,hubs=H,objective_ticks=value,cost_ticks_per_unit=COST_SCALE,
        x_ones=[[i,k] for i,k in enumerate(a)],z_ones=[[k,l,s] for (k,l),s in z.items() if k!=l],
        y_positive_micro=[[i,k,l,z[k,l],v] for (i,k,l),v in by.items() if v],
        omitted_values=0,indices_zero_based=True)
