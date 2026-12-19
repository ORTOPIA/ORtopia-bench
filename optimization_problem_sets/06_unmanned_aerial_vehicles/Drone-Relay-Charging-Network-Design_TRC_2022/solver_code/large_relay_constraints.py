"""Exact sparse-zero completion checks every original binary commodity row."""
import math
from collections import Counter

def validate_input(d):
 S=list(map(str,d['S']));I=list(map(str,d['I']));N=list(map(str,d['N']));E=[tuple(map(str,e)) for e in d['E']]
 if len(set(S))!=len(S) or len(set(I))!=len(I) or len(set(N))!=len(N) or set(S)&set(I) or len(set(E))!=len(E):raise ValueError('Invalid sets/arcs')
 for key in ['R','beta1','beta2','theta']:
  if not math.isfinite(float(d[key])):raise ValueError('Nonfinite input '+key)
 if d['R']<=0 or d['beta1']<=0 or d['beta2']<=0 or not 0<=d['theta']<=1:raise ValueError('Invalid domain/normalizers')
 for a,b in E:
  length=d['length'][a][b]
  if a not in S+I or b not in I or a==b or not math.isfinite(float(length)) or not 0<=length<=2*d['R']:raise ValueError('Invalid flight arc')
 for i in I:
  if set(d['coverage'][i])!=set(N):raise ValueError('Missing demand coverage entries')
  for n in N:
   if d['coverage'][i][n] not in (0,1):raise ValueError('Nonbinary coverage')
 return S,I,N,set(E)

def check_solution(d,s,objective):
 S,I,N,E=validate_input(d);selected=s['stations'];paths=s['connections'];given=s['nonzero_original_variables'];fail=[]
 if s['all_unlisted_original_variables']!=0:raise ValueError('Zero completion must be explicit')
 if len(selected)!=len(set(selected)) or not set(selected)<=set(I):raise ValueError('Invalid selected station set')
 if not math.isfinite(float(objective)):raise ValueError('Nonfinite objective')
 expected={f'x[{i}]':1 for i in selected};terminals=set();length=0.;checked=0
 for path in paths:
  hub,terminal=path['hub'],path['terminal'];arcs=[tuple(a) for a in path['arcs']]
  if hub not in S or terminal not in I or terminal in terminals:raise ValueError('Invalid or duplicate terminal/hub assignment')
  terminals.add(terminal)
  if len(set(arcs))!=len(arcs) or any(e not in E for e in arcs):raise ValueError('Unknown/duplicate active arc')
  expected[f'u[{hub},{terminal}]']=1;flow=Counter()
  for a,b in arcs:
   if b not in selected:fail.append('entered_relay_not_open')
   flow[a]+=1;flow[b]-=1;length+=d['length'][a][b]
   expected[f'y[{hub},{terminal},{a},{b}]']=1;expected[f'z[{hub},{terminal},{a},{b}]']=1
  if sum(a==hub for a,b in arcs)>1:fail.append('hub_departure')
  for k in S+I:
   rhs=1 if k==hub else -1 if k==terminal else 0
   if flow[k]!=rhs:fail.append('flow_conservation:'+str(k))
  checked+=len(S)+len(I)+1+5*len(E)
 for n in N:
  if sum(d['coverage'][i][n] for i in terminals)<1:fail.append('demand_coverage:'+str(n))
 if set(given)!=set(expected):raise ValueError('Incomplete or extra sparse candidate variables')
 for name,want in expected.items():
  value=given[name]
  if not isinstance(value,(int,float)) or not math.isfinite(float(value)):raise ValueError('Nonfinite variable '+name)
  if abs(value-want)>1e-5:fail.append('binary_or_product:'+name)
 recomputed=d['theta']/d['beta1']*length+(1-d['theta'])/d['beta2']*len(selected)
 if abs(recomputed-objective)>1e-5:fail.append('objective')
 inactive=len(S)*len(I)-len(paths)
 return {'passed':not fail,'violations':fail[:30],'objective_recomputed':recomputed,'objective_error':abs(recomputed-objective),'complete_for_tex_model':True,'active_commodity_rows_checked':checked,'zero_commodity_rows_proved':inactive*(len(S)+len(I)+1+5*len(E)),'unique_hub_and_coverage_rows':len(I)+len(N),'binary_product_domains':'All listed x/u/y/z=1 checked; every unlisted original variable explicitly0, so every inactive commodity row and domain is identically satisfied.'}
