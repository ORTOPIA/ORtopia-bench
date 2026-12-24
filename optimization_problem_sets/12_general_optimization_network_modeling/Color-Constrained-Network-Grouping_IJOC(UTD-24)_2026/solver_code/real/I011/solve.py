import json,math
from pathlib import Path
from fractions import Fraction as F
from time import perf_counter
c=json.loads(Path('instance.json').read_bytes())
def write(name,a):Path(name).write_text(json.dumps(a,allow_nan=False))
def emit(lo,hi,method,**d):
    assert lo<=hi and math.isfinite(lo) and math.isfinite(hi)
    write('solution.json',dict(lower_bound=lo,upper_bound=hi,method=method,**d))

# Original OMA compressed pair tape is read through a seekable view over
# the 156 parts. Never copy or expand the archive to the scratch disk.
import os,hashlib,zipfile,gzip,bisect,struct
import numpy as np
from collections import defaultdict,deque
repo=Path(os.environ['REAL_CASE']);meta=json.loads((repo/'data.zip.parts.json').read_bytes())
pins=json.loads(Path('pins.json').read_bytes())
class Parts:
    def __init__(self):self.p=0;self.n=meta['parts'][0]['size']
    def seekable(self):return True
    def seek(self,p,w=0):self.p=p+(0,self.p,meta['size'])[w];return self.p
    def tell(self):return self.p
    def read(self,n=-1):
        size=min(meta['size']-self.p,n if n>=0 else meta['size'])
        b=[]
        while size>0:
            k,t=divmod(self.p,self.n)
            with (repo/meta['parts'][k]['name']).open('rb')as f:
                f.seek(t);u=f.read(min(size,self.n-t))
            assert u;size-=len(u);self.p+=len(u);b.append(u)
        return b''.join(b)
def checked(b,d):
    assert hashlib.sha256(b).hexdigest()==d
    return b
def load(k,name,typ):
    src=Path(__file__).resolve()
    root=Path(os.environ['REAL_AUX'])
    return np.frombuffer(checked(gzip.decompress((root/(name+'.gz')).read_bytes()),pins[k]),typ)
with zipfile.ZipFile(Parts())as z:
    def member(s):return next(p for p in z.namelist()if p.endswith('/'+s))
    src=member('oma-pairs.txt.gz')
    b=c['E']['source'];assert z.getinfo(src).file_size==b['bytes']
    source=hashlib.sha256()
    with z.open(src)as stream:
        for block in iter(lambda:stream.read(4<<20),b''):source.update(block)
    assert source.hexdigest()==b['sha256']
    roots=np.frombuffer(checked(z.read(member('membership.u32')),c['E']['membership']['sha256']),'<u4')
    codes=checked(z.read(member('genome_ordinal_map.tsv')),pins['catalog']).decode('utf8').splitlines()
D=load('degree','raw_degree.u32','<u4')
H=load('old_neighbor_counts','independent_neighbor_colors.u16','<u2')
T=load('giant_forest_gamma','giant_forest_gamma.u32x2','<u4').reshape(-1,2)
root=c['E']['root_plus_one'];vertices=c['V']['stop']
assert len(D)==len(roots) and (roots==root).sum()==vertices==len(T)+1
assert (T[1:,1]>T[:-1,1]).all()and T[-1,1]<c['E']['count']
def tree(row,edge):
    j=int(np.searchsorted(T[:,1],edge))
    if j<len(T) and T[j,1]==edge:assert T[j,0]==row;return 1
    return 0
starts=[int(x.split()[2])for x in codes];color=lambda i:bisect.bisect_right(starts,i)-1
# Only complete neighborhoods with degree cross-checked against the full
# source count enter the primal search. All IDs are global source indices.
adj=defaultdict(dict)
for i,j,r,e in struct.iter_unpack('<IIII',checked(Path('candidate_incidence.u32x4').read_bytes(),pins['candidate_incidence'])):
    adj[i][j]=(r,e,tree(r,e))
for k,neighbors in json.loads(Path('neighborhoods.json').read_bytes()).items():
    for i,r,e,t in neighbors:
        assert t==tree(r,e)
        adj[int(k)][i]=(r,e,t)
A={i for i,row in adj.items() if roots[i]==root and len(row)==D[i]}
best=0;winner=None;trials=0
def test(S):
    global winner,best,trials
    trials+=1
    if len(S)<best+3 or len({color(i)for i in S})<len(S):return
    B={j for i in S for j in adj[i]if j not in S}
    if not B or not {color(j)for j in B}<={color(i)for i in S}:return
    q=sum(j in B for i in S for j in adj[i])
    if q<=best:return
    # Dense induced graphs with minimum degree >= |S|/2 have edge
    # connectivity equal to minimum degree: the smaller cut side of
    # size h contributes at least h*(delta-h+1)>=delta.
    delta=min(len(set(adj[i])&S)for i in S)
    if delta<=q or delta*2<len(S):return
    remove={e for i in S for j,(r,e,t) in adj[i].items() if t}
    if len(remove)!=len(S):return
    # Deleting exactly |S| tree edges incident on S leaves a spanning
    # tree on the complement. Replace by an induced BFS tree on S.
    todo=deque([min(S)]);seen=set(todo);add=[]
    while todo:
        i=todo.popleft()
        for j in sorted(adj[i]):
            if j in S-seen:seen.add(j);todo.append(j);add.append(adj[i][j][1])
    assert seen==S
    winner=dict(alpha_global=sorted(S),beta_global=sorted(B),basis_tree_sha=pins['giant_forest_gamma'],remove=sorted(remove),add=add,minimum_degree=delta)
    best=q
for i in sorted(A):
    test(({i}|set(adj[i]))&A)
unseen=A.copy()
while unseen:
    u=unseen.pop();S={u};todo=[u]
    while todo:
        for v in adj[todo.pop()]:
            if v in unseen:unseen.remove(v);S.add(v);todo.append(v)
    test(S)
assert winner is not None
# If q cut edges can be attained, b=|S| is at least q+2, each chosen
# vertex must see >=q+1 distinct internal colors and <=b colors in all,
# including the external neighbors. Its unavoidable external edge cost
# is at least degree minus number of distinct neighbor colors. Compute
# a lower cost per possible chosen color and select the b cheapest.
L=len(c['C']);assert L==2103
green=np.full((L,L+1),32000,dtype=np.int16);ptr=cursor=0
for i,line in enumerate(codes):
    name,n,off=line.split();off=int(off);n=int(n)
    if name not in c['C']:continue
    d=D[off:off+n][roots[off:off+n]==root]
    veryhigh=d[d>4191];d=d[(d>=501)&(d<=4191)].astype(np.int32)
    m=H[ptr:ptr+len(d)].astype(np.int32);ptr+=len(d)
    assert (m<=d).all()and (m<=L).all()
    np.minimum.at(green[cursor],m,d-m)
    if len(veryhigh):
        m0=int(veryhigh.min());v=np.arange(L+1)
        green[cursor,:]=np.minimum(green[cursor,:],m0-v)
    cursor+=1
assert cursor==L and ptr==len(H)
upper=499
for q in range(L-2,499,-1):
    costs=np.minimum.accumulate(green[:,q+1:],axis=1)[:,1:].T.copy()
    costs.sort(axis=1,kind='stable')
    pos=np.arange(len(costs))
    if np.any(costs.cumsum(axis=1)[pos,q+1+pos]<=q):
        upper=q;break
assert upper>=best
emit(best,upper,'OMA full source hash, pinned complete neighborhoods and spanning-tree exchange, color-count relaxation',decisions=winner,candidate_trials=trials,source_sha=source.hexdigest())
