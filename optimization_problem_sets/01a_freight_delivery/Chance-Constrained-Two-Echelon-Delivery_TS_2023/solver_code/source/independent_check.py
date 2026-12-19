"""Independent exact PMF/column reconstruction, using customer permutations and route cuts, plus exact-cover DP."""
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations,permutations
from math import ceil
from pathlib import Path
import argparse
import hashlib
import json
import time

def req(test,why):
    if not test:raise ValueError(why)
def frac(rec):
    req(set(rec)=={'numerator','denominator'} and type(rec['numerator']) is int and type(rec['denominator']) is int and rec['denominator']>0,'invalid rational')
    z=F(rec['numerator'],rec['denominator']);req(z.numerator==rec['numerator'] and z.denominator==rec['denominator'],'unreduced rational')
    return z
def scope(data):
    net=data['network'];dep,=net['depots'];sat,=net['satellites'];c=net['customers'];n=len(c);req(n>=1 and len({dep,sat,*c})==n+2,'specialized depot–satellite shape')
    d=data['demand']['joint_distribution'];req(d['encoding']=='finite_integer_weight_pmf','unknown law');atoms=d['atoms']
    req(all(type(row['weight']) is int and row['weight']>0 and len(row['demand'])==n and all(type(w) is int and w>=0 for w in row['demand']) for row in atoms),'invalid joint PMF')
    req(len(set(tuple(row['demand']) for row in atoms))==len(atoms),'duplicate PMF atom')
    weight=sum(a['weight'] for a in atoms);S=F(str(data['capacities']['second_echelon']));E=F(str(data['capacities']['first_echelon']));eta=F(str(data['chance_level']))
    req(E>S>0 and weight>0,'invalid domain'); theta=E//S
    means=[F(sum(a['demand'][i]*a['weight'] for a in atoms),weight) for i in range(n)]
    var=[sum(a['weight']*(a['demand'][i]-means[i])**2 for a in atoms)/weight for i in range(n)]
    feasible=set();prob={};submeans={};mask_keys={}
    if n > 20:
        # Independent support bound: in every scenario even its three
        # smallest demands in combination exceed second-echelon capacity.
        req(theta==1 and eta>0 and all(sum(sorted(a['demand'])[:3])>S for a in atoms),
            'Positive-chance large trees are restricted to at most two customers')
        masks = (sum(1<<i for i in ids) for k in range(3) for ids in combinations(range(n),k))
    else:
        masks = range(1<<n)
    for mask in masks:
        ix=[i for i in range(n) if mask>>i&1]
        load=lambda a:sum(a['demand'][i] for i in ix)
        v=F(sum(a['weight'] for a in atoms if load(a)<=S),weight);prob[mask]=v;submeans[mask]=sum((means[i] for i in ix),F(0))
        mask_keys[mask]=''.join(str(int(i in ix)) for i in range(n))
        if v>=eta:feasible.add(mask)
    req(bool(feasible),'no feasible subset')
    high=max(submeans[m] for m in feasible);total=sum(means)
    # The maximum is the first unit-decrement hit iff it is reachable; no smaller result may represent Qbar.
    req(high>0 and (total-high).denominator==1,'printed upper scan cannot produce positive maximum')
    divisor=theta*high;ceilings={c[i]:ceil(n*means[i]/divisor) for i in range(n)}
    rhs=ceil(total/divisor)
    req(set(ceilings.values())=={rhs},'unbound (3) admits distinct customer valuations')
    return c,dep,sat,theta,means,var,feasible,prob,submeans,mask_keys,high,rhs
def audit_input(data):
    c,dep,sat,theta,mu,var,valid,prob,mus,maskkey,upper,rhs=scope(data)
    n=len(c);b=data['derived'];W=data['network']['edge_costs'];g=data['valuation_guard'];tau=F(str(data['chance_level']))
    req(b['theta']==theta and frac(b['Q_bar'])==frac(b['upper_mean_bound'])==upper,'preprocessed capacities/upper mean')
    req(g['possible_customer_RHS']=={v:rhs for v in c} and g['certified_common_RHS']==g['indexed_sum_RHS']==rhs and frac(g['denominator'])==theta*upper,'valuation map')
    req(set(maskkey.values())==set(b['subset_probabilities'])==set(b['subset_means']),'subset coverage')
    for m,k in maskkey.items():req(frac(b['subset_probabilities'][k])==prob[m] and frac(b['subset_means'][k])==mus[m],'subset mean/probability mismatch')
    req(all(frac(b['customer_means'][v])==mu[i] and frac(b['customer_variances'][v])==var[i] for i,v in enumerate(c)),'marginal moments')
    vs=[dep,sat,*c];edge_rows=[]
    for u,v in combinations(vs,2):
        if u==dep and v!=sat:continue
        eid=f'e{len(edge_rows)}';edge_rows.append({'id':eid,'endpoints':[u,v],'echelon':1 if u==dep else 2,'cost':W[eid]})
    req(b['graph']=={'vertices':vs,'edges':edge_rows} and len(W)==len(edge_rows) and all(type(z) is int and z>0 for z in W.values()),'graph edges or costs')
    ei={frozenset(row['endpoints']):row['id'] for row in edge_rows};expected={}
    maxroute=max(m.bit_count() for m in valid)
    for k in range(min(n,theta*maxroute)+1):
        for order in permutations(range(n),k):
            for cuts_count in ([0] if not k else range(0,min(theta,k))):
                for cuts in combinations(range(1,k),cuts_count):
                    pos=(0,*cuts,k);blocks=[tuple(order[a:b_]) for a,b_ in zip(pos,pos[1:])] if k else []
                    if blocks!=sorted(blocks) or any(sum(1<<i for i in group) not in valid for group in blocks):continue
                    routekey=tuple(tuple(c[i] for i in group) for group in blocks);edges={ei[frozenset((dep,sat))]}
                    for gr in routekey:
                        closed=(sat,*gr,sat);edges.update(ei[frozenset((x,y))] for x,y in zip(closed,closed[1:]))
                    req(routekey not in expected,'duplicate independent reconstruction')
                    expected[routekey]=(sum(1<<i for i in order),edges,sum(W[e] for e in edges))
    by_id={};seen=set()
    for col in b['tour_trees']:
        k=col['id'];req(col['fe_route']==[dep,sat,dep] and len(col['attached'])==1 and col['attached'][0]['satellite']==sat,'FE source / single supplier')
        routes=col['attached'][0]['se_routes'];req(all(len(route)>=3 and route[0]==sat==route[-1] for route in routes),'SE source/sink')
        key=tuple(sorted(tuple(route[1:-1]) for route in routes));req(k not in by_id and key in expected and key not in seen,'missing, spurious or duplicate column')
        mask,edges,total=expected[key];seen.add(key)
        req(len(edges)==len(b['tour_tree_edges'][k]) and edges==set(b['tour_tree_edges'][k]) and b['tour_tree_costs'][k]==total,'set-based edge cost')
        req(all(type(b['customer_tour_incidence'][v][k]) is int and b['customer_tour_incidence'][v][k]==(mask>>i&1) for i,v in enumerate(c)),'customer incidence')
        by_id[k]=(mask,total)
    req(seen==set(expected),'restricted master: feasible column missing')
    req(set(b['tour_tree_edges'])==set(b['tour_tree_costs'])==set(by_id) and set(b['customer_tour_incidence'])==set(c) and all(set(row)==set(by_id) for row in b['customer_tour_incidence'].values()),'column map scope')
    def cover(selected):
        req(len(set(selected))==len(selected) and len(selected)>=rhs,'binary selection or row 3')
        req(all(sum((by_id[k][0]>>i)&1 for k in selected)==1 for i in range(n)),'non-partition')
        return sum(by_id[k][1] for k in selected)
    return by_id,n,rhs,cover,{'complete_columns':len(expected),'coverage_nonzeros':sum(m.bit_count() for m,w in by_id.values()),'chance_boundary_subsets':sum(v==tau for v in prob.values()),'rejected_subsets':(1<<n)-len(valid)}
def exact_dp(columns,n,rhs):
    mincost={}
    for mask,w in columns.values():mincost[mask]=min(w,mincost.get(mask,w))
    inf=float('inf')
    if n>20:
        import networkx as nx
        req(max(mask.bit_count() for mask in mincost)<=2 and rhs<=(n+1)//2,
            'Large matcher requires singleton and pair columns and an implied tour bound')
        single=[mincost[1<<i] for i in range(n)]
        graph=nx.Graph()
        graph.add_nodes_from(range(n))
        for i,j in combinations(range(n),2):
            pair=mincost.get((1<<i)|(1<<j))
            if pair is not None:
                saving=single[i]+single[j]-pair
                if saving>0: graph.add_edge(i,j,weight=saving)
        chosen=nx.max_weight_matching(graph)
        return sum(single)-sum(graph[i][j]['weight'] for i,j in chosen),0
    @lru_cache(None)
    def rec(mask,k):
        if mask==0:return 0 if k==0 else (mincost.get(0,inf) if k==1 else inf)
        pivot=mask&-mask
        return min((cost+rec(mask^part,max(0,k-1)) for part,cost in mincost.items() if part&pivot and part&mask==part),default=inf)
    val=rec((1<<n)-1,rhs);req(isinstance(val,int),'no finite integer cover');return val,rec.cache_info().currsize
def verify(raw,result):
    begin=time.monotonic();j=json.loads(raw)
    from columns import compile_data
    b,guard=compile_data(j)
    columns,n,rhs,cover,metrics=audit_input({**j,'derived':b,'valuation_guard':guard})
    opt,states=exact_dp(columns,n,rhs)
    req(result['input_sha256']==hashlib.sha256(raw).hexdigest() and result['status']=='OPTIMAL' and result['native_status']==2,'native optimality and binding')
    req(opt==result['objective']==cover(result['selected_trees'])==result['native_objective']==result['native_best_bound'] and result['optimality_gap']==0,'independent optimum / native bound')
    req(result['variables']==metrics['complete_columns'] and result['rows']==n+1 and result['nonzeros']==metrics['coverage_nonzeros']+len(columns),'native dimensional mismatch')
    return {'instance_id':j['metadata']['instance_id'],'passed':True,'exact_integer_optimum':opt,'dp_states':states,'printed_rhs':rhs,**metrics,'wall_seconds':time.monotonic()-begin}
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--instance',type=Path,required=True);ap.add_argument('--solution',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);a=ap.parse_args()
    result=verify(a.instance.read_bytes(),json.loads(a.solution.read_bytes()))
    with a.output.open('x',encoding='utf8') as f:json.dump(result,f,indent=2)
