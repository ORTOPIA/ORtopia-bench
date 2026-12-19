"""Original MSMIP row/domain checks via exhaustive finite-state induction."""
import numpy as np
import json,hashlib,time

def validate_input_assumptions(p,header):
 """Certify the revised input class, separately from candidate feasibility."""
 c=p['calibration'];S=c['inventory_capacity_batches_per_sku'];cap=c['regular_capacity_batches'];nt=p['stages']
 if not isinstance(nt,int) or nt<1 or not isinstance(S,int) or S<1 or not isinstance(cap,int) or cap<0:raise ValueError('Unsupported finite inventory/capacity/horizon')
 demand=np.asarray(c['demand_batches_by_regime'],dtype=float);initial=np.asarray(c['initial_inventory_batches'],dtype=float);T=np.asarray(c['transition_probabilities'],dtype=float)
 if demand.shape!=(2,2) or not np.isfinite(demand).all() or np.any(demand<0) or not np.array_equal(demand,np.round(demand)):raise ValueError('Demand must be finite nonnegative integer input')
 if initial.shape!=(2,) or not np.isfinite(initial).all() or np.any(initial<0) or np.any(initial>S) or not np.array_equal(initial,np.round(initial)):raise ValueError('Initial stock outside the reachable integer inventory set')
 if T.shape!=(2,2) or not np.isfinite(T).all() or np.any(T<0) or np.max(np.abs(T.sum(axis=1)-1))>1e-10:raise ValueError('Invalid finite conditional distribution')
 for key,shape in [('holding_cost_gbp_per_batch_week',(2,)),('regular_order_cost_gbp_per_batch',(2,2)),('emergency_cost_gbp_per_batch',(2,2))]:
  costs=np.asarray(c[key],dtype=float)
  if costs.shape!=shape or not np.isfinite(costs).all():raise ValueError('Cost expectation is not well defined')
 upper=(S+demand.max(axis=0)).astype(int).tolist()
 expected_variables=[{'name':f'{letter}{j}','lb':0,'ub':S if letter=='I' else None,'vtype':'C' if letter=='I' else 'I'} for letter in ('I','Q','E') for j in range(2)]
 expected_rows=[{'coefficients':[0,0,1,1,0,0],'sense':'<=','rhs':cap},{'coefficients':[0,0,0,0,1,0],'sense':'<=','rhs':upper[0]},{'coefficients':[0,0,0,0,0,1],'sense':'<=','rhs':upper[1]}]
 if header['stages']!=[{'id':f't{i+1}','variables':expected_variables} for i in range(nt)]:raise ValueError('Unexpected local inventory domain')
 if header['stage_constraint_sets']!={f't{i+1}':expected_rows for i in range(nt)}:raise ValueError('Explicit compact local X bounds missing or altered')
 # A constructive recourse witness for EVERY reachable predecessor inventory,
 # not just the optimized policy. Its action uses only observed demand and stock.
 for previous0 in range(S+1):
  for previous1 in range(S+1):
   previous=np.array([previous0,previous1])
   for d in demand:
    emergency=np.maximum(d-previous,0);new=np.maximum(previous-d,0)
    if np.any(new>S) or np.any(emergency>upper) or not np.array_equal(new-emergency-previous,-d):raise ValueError('Relative complete recourse witness failed')
 return {'scope':'This exact registered finite inventory input; not a blanket claim about other MSMIP inputs.','all_input_class_assumptions_satisfied':True,'compact_stage_X':True,'relative_complete_recourse':True,'expected_cost_defined':True,'expected_stage_diameter_finite':True,'complete_policy_bounded':True,'per_sku_global_emergency_upper':upper,'per_sku_global_regular_upper':[cap,cap],'stage_diameter_upper_bound':float(np.sqrt(2*S*S+2*cap*cap+sum(v*v for v in upper))),'bound_proof':'State balance gives Q+E=I-I_previous+d <= S+d <= S+max(d); Q,E and I_previous are nonnegative. The new E bounds are redundant for the entire original feasible policy set, including the fixed initial-stock root.','recourse_proof':'For any reachable integer previous stock, choose Q=0, E=max(d-previous,0), I=max(previous-d,0). This respects both explicit E bounds, stock bounds, shared capacity and balance for either demand regime; repeat at every history. Initial stock, demand and integer orders make every reachable stock integer.','compactness_proof':'Revised X is closed and all six coordinates bounded: inventory [0,S], regular orders [0,cap], emergency orders [0,S+max(d)]. Finite horizon and finite distribution imply integrable diameter and finite cost.','equivalence_scope':'Complete feasible nonanticipative policies and objectives unchanged; isolated X_t is strictly tightened by explicit redundant-for-full-policy rows.','original_input_changed':True,'tex_changed':False}

def check_policy(p,solution,objective,tolerance=1e-5):
 c=p['calibration'];S=c['inventory_capacity_batches_per_sku'];nt=p['stages'];po=np.asarray(solution['policy'],dtype=float);ns=(S+1)**2
 if po.shape!=(nt,2,ns,4):raise ValueError('Incomplete week/regime/state/action policy')
 if not np.isfinite(po).all() or not np.isfinite(float(objective)):raise ValueError('Nonfinite policy/objective')
 if np.max(np.abs(po-np.round(po)))>tolerance:raise ValueError('Noninteger orders or unreachable fractional inventory')
 po=np.round(po).astype(np.int64);inv=np.array([(a,b) for a in range(S+1) for b in range(S+1)],dtype=np.int64)
 T=np.asarray(c['transition_probabilities'],dtype=float);initial=np.asarray(c['initial_inventory_batches'],dtype=float)
 if T.shape!=(2,2) or not np.isfinite(T).all() or np.any(T<0) or np.max(np.abs(T.sum(axis=1)-1))>1e-10:raise ValueError('Invalid Markov conditional probabilities')
 if initial.shape!=(2,) or not np.isfinite(initial).all() or np.any(initial<0) or np.any(initial>S) or not np.array_equal(initial,np.round(initial)):raise ValueError('Invalid fixed initial inventory')
 dist=np.zeros((2,ns));dist[0,int(initial[0]*(S+1)+initial[1])]=1.;expected=0.;failure=[];stagechecks=[]
 for t in range(nt):
  following=np.zeros_like(dist);stagecost=0.
  for regime in range(2):
   action=po[t,regime];new=action[:,:2];q=action[:,2:];demand=np.asarray(c['demand_batches_by_regime'][regime]);emergency=new-inv+demand-q
   if np.any(new<0) or np.any(new>S):failure.append('inventory_bounds')
   if np.any(q<0) or np.any(emergency<0):failure.append('order_nonnegative')
   if np.any(q.sum(axis=1)>c['regular_capacity_batches']):failure.append('shared_regular_capacity')
   emergency_upper=np.array([S+max(row[j] for row in c['demand_batches_by_regime']) for j in range(2)])
   if np.any(emergency>emergency_upper):failure.append('explicit_emergency_upper_bounds')
   if not np.array_equal(new-q-emergency-inv,np.broadcast_to(-demand,new.shape)):failure.append('state_balance')
   if not np.array_equal(emergency,np.round(emergency)):failure.append('emergency_integrality')
   # All present decisions use only time, observed regime and inventory reached
   # by past decisions. This is a full measurable policy for every tree history.
   if failure:continue
   costs=(new*np.asarray(c['holding_cost_gbp_per_batch_week'])+q*np.asarray(c['regular_order_cost_gbp_per_batch'][regime])+emergency*np.asarray(c['emergency_cost_gbp_per_batch'][regime])).sum(axis=1)
   if not np.isfinite(costs).all():raise ValueError('Nonfinite state cost')
   stagecost+=float(dist[regime]@costs);state=new[:,0]*(S+1)+new[:,1]
   for next_regime in range(2):np.add.at(following[next_regime],state,dist[regime]*T[regime,next_regime])
  if failure:break
  if abs(following.sum()-1)>1e-9:failure.append('probability_mass')
  expected+=stagecost;stagechecks.append({'stage':t+1,'history_nodes_covered':1<<t,'probability_mass':float(dist.sum()),'cost':stagecost});dist=following
 if abs(expected-objective)>tolerance*max(1,abs(expected)):failure.append('objective')
 return {'passed':not failure,'violations':sorted(set(failure)),'complete_for_tex_decision_constraints':True,'state_actions_checked':nt*2*ns,'native_history_nodes_covered':(1<<nt)-1,'original_state_capacity_rows_covered':3*((1<<nt)-1),'explicit_emergency_bound_rows_covered':2*((1<<nt)-1),'all_native_linear_rows_covered':5*((1<<nt)-1),'full_original_variable_domains_covered':6*((1<<nt)-1),'objective_recomputed':expected,'objective_error':abs(expected-objective),'stage_checks':stagechecks,'initial_condition':'x0 is fixed0; root b contains fixed initial stock. Later balances use actual predecessor policy stock.','nonanticipativity':'Every history is decoded by its observed regime sequence and prior inventory; one deterministic action per history, no future branch input.','domain_note':'Inventory continuous in native model; integer initial stock, demand and integer Q/E imply integer reachable stock. All Q/E nonnegative integer; inventory0..S; exact sharedQcapacity; explicit per-SKU emergency upper S+max(demand).'}

def recipe_stream_digest(p,inventory_module,deadline):
 # Recreate every byte of the historical native serialization in bounded-memory
 # chunks and hash only. No data or solution file is written.
 header=inventory_module.header(p);prefix=(json.dumps(header,ensure_ascii=False,separators=(',',':'),allow_nan=False)[:-1]+',"scenario_tree":{"nodes":[\n').encode()
 digest=hashlib.sha256();digest.update(prefix);size=len(prefix);rows=0;lastprob=np.array([1.]);T=np.asarray(p['calibration']['transition_probabilities'])
 for lev in range(p['stages']):
  length=1<<lev;start=length-1
  if lev==0:prob=np.array([1.])
  else:
   prob=np.empty(length);parent_regime=np.arange(len(lastprob))%2 if lev>1 else np.zeros(1,dtype=int)
   prob[0::2]=lastprob*T[parent_regime,0];prob[1::2]=lastprob*T[parent_regime,1]
  templates=[json.dumps(inventory_module.body(p,lev,r),separators=(',',':'),allow_nan=False)[1:-1].encode() for r in range(2)]
  for lo in range(0,length,32768):
   if time.monotonic()>deadline:raise TimeoutError('Native complete-input binding exceeded3600 seconds')
   hi=min(length,lo+32768);chunks=[]
   for k in range(lo,hi):
    n=start+k;regime=k%2 if lev else 0;first=(b'' if n==0 else b',\n')+f'{{"id":"n{n}","stage":"t{lev+1}","probability":{float(prob[k])!r}'.encode()
    if n:first+=f',"parent":"n{(n-1)//2}"'.encode()
    chunks.append(first+b','+templates[regime]+b'}')
   block=b''.join(chunks);digest.update(block);size+=len(block);rows+=hi-lo
  lastprob=prob
 suffix=b'\n]}}\n';digest.update(suffix);size+=len(suffix)
 return {'decompressed_sha256':digest.hexdigest(),'decompressed_bytes':size,'nodes':rows}
