"""Independent exact quantity-segment deviation verifier for P0475's peer calibration."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
import json,hashlib,sys
def get(f):return json.loads(Path(f).read_bytes())
def digest(f):return hashlib.sha256(Path(f).read_bytes()).hexdigest()
def verify(i,packet,shops):
 assert i['competition_convention']=='own_reference_plus_peer'
 assert i['reference_convention']=='unadjusted_consumer_price_index'
 assert packet['instance_id']=='iowa_spirits_competition' and packet['problem_id']=='P0475'
 s=packet['decisions']['products']
 assert len(shops)==len({r[0] for r in shops})==1365 and len(i['manufacturers'])==4
 assert set(s)==set(i['product_order']) and len(s)==4
 w=list(map(F,i['shock_probabilities']));e=list(map(F,i['shock']))
 assert len(e)==len(w)==2 and sum(w)==sum(r*p for r,p in zip(w,e))==1 and min(e)>0 and min(w)>0
 gamma=F(i['risk_aversion']);eta=F(i['eta']);beta=F(i['county_competition_share'])
 assert gamma>0 and 0<eta<1 and 0<beta<1 and (1-eta)**2==gamma**2*sum(r*(p-1)**2 for r,p in zip(w,e))
 blocks=checks=0;profits={h:F(0) for h in i['manufacturers']}
 for col,k in enumerate(i['product_order'],2):
  t=s[k];v=F(t['price_cents']);Z={h:F(z)for h,z in t['manufacturer_bottles'].items()}
  assert set(Z)==set(profits) and min(Z.values())>=0
  S=sum(Z.values());assert S==F(t['total_bottles']) and min(S-y for y in Z.values())>0
  groups=defaultdict(list)
  for row in shops:
   q=row[col];assert q>0
   groups[row[1]].append(q)
  assert set(groups)==set(i['county_reference_cents']) and len(groups)==99
  levels=defaultdict(F)
  for g,vol in groups.items():
   r=i['county_reference_cents'][g][k];Q=sum(vol)
   assert r>0
   # Solve D_j u_j + rank1 sum u_l = 1. D_j = 1/q_j - beta/Q.
   b=beta/Q
   inv=[1/(F(1,q)-b) for q in vol];assert min(inv)>0
   U=sum(inv)/(1+b*sum(inv))
   coeff=[a*(1-b*U)for a in inv]
   assert min(coeff)>0 and sum(coeff)==U
   for u,q in zip(coeff,vol):
    assert u/q+b*(U-u)==1
    checks+=1
   levels[eta*r]+=U
  # Integrate clearing by quantity segments, in contrast to the producer's price-space enumeration.
  cuts=sorted(levels,reverse=True)
  A=B=F(0);prior_break=F(0);best={h:F(0)for h in profits};clears=0
  costs={h:i['supplier_cost_cents'][h][k] for h in profits}
  for j,r in enumerate(cuts):
   A+=2*levels[r];B+=levels[r]/r
   assert A-B*2*r==prior_break
   next_break=A-2*B*cuts[j+1] if j+1<len(cuts) else None
   if v<=2*r and (next_break is None or v>2*cuts[j+1]):
    assert A-B*v==S;clears+=1
   for h,y in Z.items():
    rivals=S-y
    if next_break is not None and next_break<rivals:continue
    lo=max(F(0),prior_break-rivals)
    opt=max(lo,(A-rivals-B*costs[h])/2)
    if next_break is not None:opt=min(opt,next_break-rivals)
    val=opt*((A-rivals-opt)/B-costs[h])
    best[h]=max(best[h],val);blocks+=1
   prior_break=next_break
  assert clears==1
  for h,y in Z.items():
   assert (v-costs[h])*y==best[h]
   profits[h]+=best[h]/100
 assert checks==5460
 return dict(passed=True,retailer_complementarities=checks,quantity_segments=blocks,manufacturer_product_responses=16,positive_deviation_max=0,firm_USD={h:float(v) for h,v in profits.items()},scalar_optimum=None)
def check(pid,instance,solution,scratch):
 if not __debug__:return dict(passed=None,reason='run without -O')
 oldlimit=sys.get_int_max_str_digits()
 try:
  sys.set_int_max_str_digits(200000)
  packet=get(solution);r=Path(instance).with_name('retailers.json')
  assert pid=='P0475' and packet['instance_sha256']==digest(instance) and packet['retailer_sha256']==digest(r)
  assert digest(r)=='0a15922590942421d16a038d7251b72487e7035e6ff1c88d02615c109f420287'
  return verify(get(instance),packet,get(r))
 except (AssertionError,KeyError,TypeError,ValueError,ArithmeticError,IndexError) as e:
  return dict(passed=False,reason=type(e).__name__)
 finally:sys.set_int_max_str_digits(oldlimit)
