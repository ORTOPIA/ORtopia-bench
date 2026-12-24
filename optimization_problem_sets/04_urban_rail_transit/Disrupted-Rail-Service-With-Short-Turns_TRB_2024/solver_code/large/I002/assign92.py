import sys,json,numpy as np,heapq,subprocess
from pathlib import Path
base=Path(sys.argv[0]).resolve().parent
root=Path('sync87/git')/sys.argv[1]
sys.path.insert(0,str(root/'solver_code'))
d=json.loads((root/'data_instances/large/I002/instance.json').read_bytes())
a=json.loads((base/'P0092.json').read_bytes())
import connected_rail as m
jobs=m.calendar_unpack(d,a['solution']['service_table_i32z']).copy()
z=d['completed_model_data'];paths=m.rail_paths(z)
fleets=[[],[]];times=jobs[:,4];events=[]
def tag(c):
 return f'0-{c}' if c<z['fleet_by_side'][0]else f"1-{c-z['fleet_by_side'][0]}"
for side in [0,1]:
 n=len(z['initial_earliest_turn_s'][side])
 off=sum(z['fleet_by_side'][:side])
 for j in range(n,z['fleet_by_side'][side]):
  c=off+j;ready=z['T0_s']-z['depot_initial_stagger_s'][side][j-n]
  heapq.heappush(fleets[side],(ready,tag(c),c))
for h,inds in enumerate(m.calendar_axis(d,jobs)):
 r,ph=divmod(h,3)
 path,offset,*_=paths[h]
 if ph==0:
  for i in inds:
   c=int(jobs[i,3])
   heapq.heappush(fleets[r],(int(times[i]+offset[-1])+z['depot_shunt_s'][r],tag(c),c))
 elif len(inds):
  events.append(np.column_stack((times[inds]+offset[0],np.full(len(inds),r),times[inds],np.full(len(inds),int(path[0]!=0)),np.full(len(inds),int(path[-1]!=0)),times[inds]+offset[-1],inds)).astype(np.int32))
e=np.concatenate(events);seq=np.lexsort((e[:,2],e[:,1],e[:,0]));diff=0
for ori,r,eta,side,last,arrival,i in e[seq]:
 ready,label,c=heapq.heappop(fleets[side])
 if ready>ori: raise ArithmeticError(f'No eligible train ready. Needed {ori} earliest {ready}')
 if jobs[i,3]!=c:diff+=1;jobs[i,3]=c
 heapq.heappush(fleets[last],(int(arrival)+z['depot_shunt_s'][last],label,c))
print('FIFO identity changes',diff,flush=True)
m.calendar_check_schedule(d,jobs)
v=-m.calendar_eval(d,jobs)['cost']
print('cost',v,flush=True)
packet=dict(rail_primal=m.calendar_pack(jobs),objective=v)
p=base/'P0092-reassign.json'
p.write_text(json.dumps(packet))
run=subprocess.run([sys.executable,'-B','tools/evaluate_solution.py','P0092','large','I002','--solution',str(p),'--timeout','260'],cwd='sync87/git',capture_output=True,timeout=290)
(base/'P0092-reassign.out').write_bytes(run.stdout)
print(run.stdout[:600],flush=True)