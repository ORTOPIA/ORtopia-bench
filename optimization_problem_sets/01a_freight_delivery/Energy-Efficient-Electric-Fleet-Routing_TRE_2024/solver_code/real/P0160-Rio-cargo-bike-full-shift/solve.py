from pathlib import Path
import json,sys,subprocess
x=json.load(open('input.json'))
n=len(x['orders'])
data=[n,*[t[1] for t in x['orders']],*x['service'],*x['charging_power'],x['preparation'],x['period_begin'][1],*x['speed_mps'],*x['mWh_per_m']]
for r in x['metres']:data.extend(r)
for a in x['fleet']:data.extend(a[t] for t in ['start','back','off','capacity','initial','reserve','terminal','charger'])
out=subprocess.check_output([sys.argv[1]],input=' '.join(map(str,data)),text=True)
print(out[:670])
rows=iter(out.splitlines())
lo,hi,relax,early,count=map(int,next(rows).split())
z=dict(lower=lo,upper=hi,no_charge=(relax if relax<1000000000 else None),no_charge_partitions=early,partitions=count,paths=[])
if hi<1000000000:
 for i in range(3):
  p=list(map(int,next(rows).split()))
  z['paths'].append(dict(energy=p[0],visit=p[1::2],replenish=p[2::2]))
print(z)
json.dump(z,open('solution.json','w'))
