"""Preserve the complete ORTEC travel matrix and pool observed positive workloads."""
import hashlib,json
from collections import Counter
from pathlib import Path
def parse():
    src=Path('ORTEC-n701-k64.vrp').read_bytes()
    assert hashlib.sha256(src).hexdigest()=='d1121997dbcd8f315fd2de5f3a0d94895f5e8cfb4d261ad8eac8aec17690d466'
    lines=src.decode().splitlines()
    field=lambda name:next(l.split(':',1)[1].strip() for l in lines if l.startswith(name+' '))
    n=int(field('DIMENSION'));Q=int(field('CAPACITY'))
    assert field('EDGE_WEIGHT_FORMAT')=='LOWER_ROW' and field('EDGE_WEIGHT_TYPE')=='EXPLICIT'
    a=lines.index('EDGE_WEIGHT_SECTION');b=lines.index('NODE_COORD_SECTION');c=lines.index('DEMAND_SECTION');e=lines.index('DEPOT_SECTION')
    tokens=[int(v) for line in lines[a+1:b] for v in line.split()];assert len(tokens)==n*(n-1)//2
    C=[[0]*n for i in range(n)];k=0
    for i in range(1,n):
        for j in range(i):C[i][j]=C[j][i]=tokens[k];k+=1
    xy=[list(map(float,l.split()[1:])) for l in lines[b+1:c]]
    demand=[int(l.split()[1]) for l in lines[c+1:e]]
    assert list(map(int,(l.split()[0] for l in lines[c+1:e])))==list(range(1,n+1))
    assert lines[e+1:e+3]==['1','-1'] and len(xy)==len(demand)==n==701 and demand[0]==0 and min(demand[1:])>0
    return C,xy,demand,Q
if __name__=='__main__':
    C,xy,de,Q=parse();freq=sorted(Counter(de[1:]).items())
    obj=dict(customer_ids=list(range(2,len(de)+1)),depot_id=1,capacity=Q,common_positive_demand_frequency=freq,observations=len(de)-1,
             target_fill_rate='9/10',travel_cost='complete LOWER_ROW seconds in ORTEC-n701-k64.vrp',demand_model='independent draws from the pooled positive workloads')
    Path('instance.json').write_text(json.dumps(obj,indent=2)+'\n')
    print(Q,freq,sum(de))
