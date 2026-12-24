from path433 import *
from itertools import combinations
import collections,subprocess
def strict(name):
 f=P(name+'.json')
 check=root.parent.parent/'base/P0433/solver_code/check_feasibility.py'
 z=subprocess.run([sys.executable,'-B',str(check),'--scale','real','--instance-file',str(r/'instance.json'),'--solution',str(f.resolve()),'--strict'],capture_output=True,timeout=60)
 if z.returncode:print(z.stderr[-140:],z.stdout[-340:],flush=True)
 assert not z.returncode
 v=json.loads(z.stdout);assert v['passed']and v['strict']and v['instance_sha256']==d.get('instance_sha256',hashlib.sha256(raw).hexdigest())
 f.with_suffix('.strict').write_bytes(z.stdout)
 return v['value']
def reopt(sl,group,subsets,slots,hits,limit):
 cap=sum(prices[i]for i in sl)
 # All columns drawn from the union. At least one column must connect the chosen routes.
 ids=[col for l in range(1,len(group)+1) for block in combinations(group,l) for col in subsets.get(block,[])]
 ids.sort(key=lambda i:prices[i]/lengths[i])
 vals=[prices[i] for i in ids];masks=[bit[i] for i in ids]
 available={};neighbors=[];todo=[]
 for k,i in enumerate(ids):
  a=1<<k
  if hits[i]==group:todo.append(k)
  for x in slots[i]:available[x]=available.get(x,0)|a
 avoid=[~sum0(available[x]for x in slots[j])for j in ids]
 universe=sum0(bit[i]for i in sl)
 order=sorted(available,key=lambda i:(available[i].bit_count(),-prices[i]))
 memo={};visited=0;solution=None
 def go(mask,live,limit0):
  nonlocal visited
  if not mask:return 0,()
  if mask in memo and memo[mask]>=limit0:return limit0,()
  visited+=1
  if visited%128==0 and time.monotonic()>=limit:raise TimeoutError
  options=0;few=1<<28;floor=0;seen=0
  for i in order:
   q=1<<i
   if not mask&q:continue
   ok=available[i]&live
   c=ok.bit_count()
   if c<few:few=c;options=ok
   if few==1:
    k=(options&-options).bit_length()-1
    if vals[k]>=limit0:return limit0,()
    v,t=go(mask^masks[k],live&avoid[k],limit0-vals[k])
    return v+vals[k],(ids[k],)+t
   if seen&ok:continue
   seen|=ok
   cheap=10**9
   while ok:
    b=ok&-ok;ok^=b;l=b.bit_length()-1
    if vals[l]<cheap:cheap=vals[l]
   floor+=cheap
   if floor>=limit0:
    memo[mask]=max(floor,memo.get(mask,0));return limit0,()
  bound=limit0;answer=()
  while options:
   a=options&-options;options^=a;k=a.bit_length()-1
   if vals[k]>=bound:continue
   v,t=go(mask^masks[k],live&avoid[k],bound-vals[k])
   if v+vals[k]<bound:bound=v+vals[k];answer=(ids[k],)+t
  memo[mask]=max(bound,memo.get(mask,0))
  return bound,answer
 for k in todo:
  if cap<=vals[k]:continue
  v,t=go(universe^masks[k],((1<<len(ids))-1)&avoid[k],cap-vals[k])
  if vals[k]+v<cap:cap=vals[k]+v;solution=(ids[k],)+t
 return cap,solution,visited
def sum0(blocks):
 ans=0
 for x in blocks:ans|=x
 return ans
def run(sec):
 global slots,prices,lengths,bit
 begin=time.monotonic()
 seed=sys.argv[2] if len(sys.argv)>2 else 'replicate162/candidate.json'
 best=list(json.loads(P(seed).read_bytes())['decisions']['selected_columns']);assert len(set(best))==len(best)
 prices=cost.tolist();lengths=size.tolist()
 slots=[tuple(seq[i,:size[i]].tolist())for i in range(m)]
 bit=[sum(1<<x for x in s)for s in slots]
 canon={}
 for i in np.flatnonzero(valid).tolist():
  c=bit[i]
  if c not in canon or prices[i]<prices[canon[c]]:canon[c]=i
 expiry=begin+sec
 print('initial',len(canon),sum(prices[i] for i in best),flush=True)
 tried=set();passes=0
 while time.monotonic()<expiry:
  owner={x:k for k in best for x in slots[k]}
  assert len(owner)==n
  bins=collections.defaultdict(list);hits={}
  for i in canon.values():
   s=tuple(sorted({owner[x]for x in slots[i]}))
   if len(s)>8:continue
   bins[s].append(i);hits[i]=s
  keys=[s for s in bins if 2<=len(s)<=8 and s not in tried]
  def ranking(s):
   excess=sum(prices[k]for k in s)
   room=sum(lengths[k]for k in s)
   work=min((prices[k]+1400*(room-lengths[k]))for k in bins[s])
   return (excess-work)/(10+room)**1.35
  keys.sort(key=ranking,reverse=True);used=set();gain=0;calls=0
  for u,group in enumerate(keys):
   if time.monotonic()>=expiry:break
   if not used.isdisjoint(group):continue
   if len(group)>3 and passes==0:continue
   try:v,t,c=reopt(group,group,bins,slots,hits,min(expiry,time.monotonic()+(0.045 if passes<2 else .19)))
   except TimeoutError:continue
   calls+=c;tried.add(group)
   if t:
    delta=sum(prices[i]for i in group)-v;gain+=delta
    best=[k for k in best if k not in group]+list(t)
    value=sum(prices[i]for i in best)
    name='block162-'+str(value)
    assert save(name,np.asarray(best,np.int32))==value and strict(name)==value
    used.update(group);print('improve',value,len(best),group,t,round(time.monotonic()-begin,2),flush=True)
   if u%300==0:print('progress',passes,u,len(keys),len(tried),gain,calls,round(time.monotonic()-begin,2),flush=True)
  passes+=1
  if passes>=3 and not gain:break
 print('done',sum(prices[i]for i in best),len(best),time.monotonic()-begin)
if __name__=='__main__':run(int(sys.argv[1]))