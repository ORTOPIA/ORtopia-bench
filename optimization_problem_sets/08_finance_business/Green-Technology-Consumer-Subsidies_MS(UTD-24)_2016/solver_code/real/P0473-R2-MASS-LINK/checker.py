"""P0473. Exact certificate for the user-confirmed continuous nonnegative production domain."""
from fractions import Fraction as Q
from pathlib import Path
import sys,json,hashlib
ROOT=Path(__file__).resolve().parent
def need(test,msg):
 if not test:raise ValueError(msg)
def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def load(path):
 def unique(items):
  d=dict(items);need(len(items)==len(d),'duplicate key');return d
 return json.loads(Path(path).read_bytes(),object_pairs_hook=unique)
def write(path,data):Path(path).write_text(json.dumps(data,sort_keys=True,ensure_ascii=False,indent=1)+'\n',encoding='utf8')
def validate(x):
 need(x['problem_id']=='P0473' and x['model_sha256']==sha(ROOT/'mathematical_model.tex'),'model binding')
 need(x['production_domain']=={'variable':'q','type':'continuous','lower':0,'upper':None},'production domain')
 need(x['suppliers']==x['periods']==1 and x['decision_order']==['r',['p','q'],'epsilon'],'timing')
 need(x['shock']['law']=='uniform' and x['shock']['low']==-x['shock']['high'],'noise')
 need(x['underage_penalty']==x['salvage']==0,'payoff')
 need(x['nominal']['formula']=='l=intercept-alpha*(p-r); if l>=h use l, otherwise h/(1+t+t^2), t=(h-l)/h','mean')
 b,d,h=[Q(x['nominal'][k]) for k in ['alpha','intercept','h']]
 c,s,G=Q(x['marginal_cost']),Q(x['shock']['high']),Q(x['known_target'])
 Y=d-b*c
 need(min(c,b,s)>0 and G>Y>2*h and h>s and b*c>s,'data assumptions')
 # Every subsidy increases Y. Bounds at r=0 and a positive derivative of the
 # comparison gap give strict dominance of the tail at all nonnegative r.
 need((Y-s)**2>4*h*(Y-h) and 2*(Y-s)>4*h,'tail dominance')
 need(-2*b+2*s/c<0,'strict concavity')
 return b,d,h,c,s,G
def outcome(x,p,q,r):
 b,d,h,c,s,G=validate(x)
 p,q,r=map(Q,(p,q,r))
 need(q>=0,'negative production')
 need(r>=0,'negative subsidy')
 y=d-b*(p-r)
 if y<h:
  t=(h-y)/h;y=h/(1+t+t*t)
 l,u=y-s,y+s
 # Integrate min(q,D) under the full uniform law, with no truncation of D.
 sales=q if q<=l else (y if q>=u else ((q*q-l*l)/2+q*(u-q))/(2*s))
 return y,sales,p*sales-c*q
def check(x,sol):
 b,d,h,c,s,G=validate(x)
 need(set(sol)=={'pid','instance_sha256','model_sha256','decisions','objective','lower','upper'},'solution fields')
 need(sol['pid']=='P0473' and sol['instance_sha256']==sha(ROOT.parents[2]/'data_instances/real/P0473-R2-MASS-LINK/instance.json') and x==load(ROOT.parents[2]/'data_instances/real/P0473-R2-MASS-LINK/instance.json') and sol['model_sha256']==x['model_sha256'],'version')
 vals=sol['decisions']
 need(set(vals)=={'p','q','r'}and all(type(v)in(int,str)for v in vals.values()),'rational actions')
 p,q,r=[Q(vals[k])for k in ('p','q','r')]
 y,sales,profit=outcome(x,p,q,r)
 # p>c is a conclusion for a profit-maximizing response, not a domain restriction.
 need(p>c and profit>0 and y>=h and y-s<q<y+s,'optimal response region')
 need(p*(y+s-q)==2*c*s and sales==b*(p-c),'supplier stationarity')
 need(sales==G,'adoption at minimal subsidy')
 direct=G*(c+G/b+(G+s*(b*c/(b*c+G))**2-d)/b)
 need(r*sales==direct and all(Q(sol[k])==direct for k in ('lower','objective','upper')),'cost proof')
 return dict(feasible=True,optimal=True,units=str(sales),profit=str(profit),lower=str(direct),upper=str(direct),gap=0)
