"""Read an entire official ORTEC static instance without inferring geographic locations."""
from array import array
from collections import Counter,defaultdict
from pathlib import Path
import hashlib,json,re
d=Path(__file__).resolve().parent
def read_instance(path):
    fields={};data={};section=None
    for line in path.read_text().splitlines():
        line=line.strip()
        if not line or line=='EOF':continue
        if line.endswith('_SECTION'):
            section=line;data[section]=[]
        elif section is None:
            k,v=line.split(':',1);fields[k.strip()]=v.strip()
        else:
            data[section].append(tuple(map(int,line.split())))
    n=int(fields['DIMENSION'])
    matrix=data['EDGE_WEIGHT_SECTION'];assert len(matrix)==n and all(len(row)==n and row[i]==0 and min(row)>=0 for i,row in enumerate(matrix))
    attrs={}
    for name in ['NODE_COORD_SECTION','DEMAND_SECTION','SERVICE_TIME_SECTION','TIME_WINDOW_SECTION']:
        v=data[name];assert [a[0] for a in v]==list(range(1,n+1));attrs[name]=[a[1:] for a in v]
    assert data['DEPOT_SECTION']==[(1,),(-1,)]
    return fields,matrix,attrs
