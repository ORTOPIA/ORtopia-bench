"""Generate complete two-echelon instance data and enumerate the original elementary columns."""
from itertools import combinations,permutations,product
from fractions import Fraction
from math import ceil
def rr(q):
    q=Fraction(q);return {'numerator':q.numerator,'denominator':q.denominator}
def fraction(x):return Fraction(str(x))
def all_subsets(customers):
    for r in range(len(customers)+1):
        yield from combinations(customers,r)
def compile_data(data):
    net=data['network'];dep,=net['depots'];sat,=net['satellites'];customers=net['customers'];verts=[dep,sat,*customers]
    assert len(verts)==len(set(verts))
    nv=len(customers);fe=fraction(data['capacities']['first_echelon']);se=fraction(data['capacities']['second_echelon'])
    if not (fe>se>0):raise ValueError('Invalid capacities')
    theta=fe//se;eta=fraction(data['chance_level'])
    atoms=data['demand']['joint_distribution']['atoms'];weights=sum(row['weight'] for row in atoms)
    if not (atoms and all(type(row['weight']) is int and row['weight']>0 and len(row['demand'])==nv and all(type(v) is int and v>=0 for v in row['demand']) for row in atoms) and len({tuple(row['demand']) for row in atoms})==len(atoms)):raise ValueError('Incomplete PMF encoding')
    means={v:Fraction(sum(a['weight']*a['demand'][idx] for a in atoms),weights) for idx,v in enumerate(customers)}
    variances={v:sum(Fraction(a['weight'],weights)*(a['demand'][i]-means[v])**2 for a in atoms) for i,v in enumerate(customers)}
    probs={};submeans={};feasible=[]
    subsets = all_subsets(customers)
    if nv > 20:
        # Every scenario has at least this much demand at each visited customer.
        # Hence all larger subsets have zero service probability. All feasible
        # subsets are still enumerated explicitly and no route column is lost.
        lower = min(min(atom['demand']) for atom in atoms)
        if lower <= 0 or eta <= 0 or se // lower > 2 or theta != 1:
            raise ValueError('Large master requires a positive chance threshold and at most a two-stop SE tour per tree')
        subsets = (group for k in range(3) for group in combinations(customers,k))
    for subset in subsets:
        mask=''.join('1' if v in subset else '0' for v in customers);ix=[i for i,v in enumerate(customers) if v in subset]
        prob=Fraction(sum(a['weight'] for a in atoms if sum(a['demand'][i] for i in ix)<=se),weights)
        mean=sum((means[v] for v in subset),Fraction(0))
        probs[mask]=prob;submeans[mask]=mean
        if prob>=eta:feasible.append((subset,mean))
    feasible_means={v for _,v in feasible}
    if not feasible_means:raise ValueError('No feasible subset')
    scan=sum(means.values());upper=max(feasible_means)
    while scan>=0 and scan not in feasible_means:scan-=1
    if scan!=upper or scan<=0:raise ValueError('Unreachable or nonpositive upper bound')
    denom=theta*upper
    scores={i:ceil(nv*m/denom) for i,m in means.items()};indexed=ceil(sum(means.values())/denom)
    if set(scores.values())!={indexed}:raise ValueError('Unresolved (3): divergent numerical RHS across customer valuations')
    all_edges=[(dep,sat),*[(sat,v) for v in customers],*combinations(customers,2)]
    edges=[];lookup={}
    for i,(u,v) in enumerate(all_edges):
        eid=f'e{i}';lookup[frozenset([u,v])]=eid
        edges.append({'id':eid,'endpoints':[u,v],'echelon':1 if i==0 else 2,'cost':net['edge_costs'][eid]})
    if len(net['edge_costs'])!=len(edges):raise ValueError('Extra edge')
    options=sorted(t for subset,_ in feasible if subset for t in permutations(subset))
    trees=[];tree_edges={};tree_costs={};incidence={c:{} for c in customers}
    # The family has exactly one FE depot and one satellite. Within that FE route
    # the SE routes form an unordered set; orientation of each sequence is preserved.
    for count in range(0,min(theta,len(customers))+1):
        for routes in combinations(options,count):
            visited=[v for route in routes for v in route]
            if len(set(visited))!=len(visited):continue
            key=f't{len(trees):04}';closed=[[sat,*r,sat] for r in routes]
            eids={lookup[frozenset((dep,sat))]}
            for r in closed:
                for left,right in zip(r,r[1:]):eids.add(lookup[frozenset([left,right])])
            used=sorted(eids,key=lambda e:int(e[1:]))
            trees.append({'id':key,'fe_route':[dep,sat,dep],'attached':[{'satellite':sat,'se_routes':closed}]})
            tree_edges[key]=used;tree_costs[key]=sum(net['edge_costs'][e] for e in used)
            for c in customers:incidence[c][key]=int(c in visited)
    built={'graph':{'vertices':verts,'edges':edges},'theta':theta,'customer_means':{v:rr(q) for v,q in means.items()},
        'customer_variances':{v:rr(q) for v,q in variances.items()},'subset_means':{m:rr(q) for m,q in submeans.items()},'subset_probabilities':{m:rr(q) for m,q in probs.items()},
        'Q_bar':rr(upper),'upper_mean_bound':rr(upper),'tour_trees':trees,'tour_tree_edges':tree_edges,'tour_tree_costs':tree_costs,'customer_tour_incidence':incidence}
    return built,{'possible_customer_RHS':scores,'indexed_sum_RHS':indexed,'certified_common_RHS':indexed,'source_c_binding':'unresolved; the integer value is invariant on this instance','denominator':rr(denom)}


def ring_parameters(data):
    """Validate a compact representation of the full graph and finite weather law."""
    net=data['network'];weather=data['demand']['joint_distribution']
    n=net['customers']['count']
    require_ring=(type(n) is int and n>=12 and n%4==0 and
        net['depots']==['D'] and net['satellites']==['S'] and
        net['customers']=={'encoding':'cyclic_integer_ids','first':0,'count':n} and
        weather=={'encoding':'uniform_circular_front','states':n,
                 'low_window':3*n//4+1,'low_demand':n,'high_demand':2*n} and
        data['capacities']=={'first_echelon':3*n,'second_echelon':2*n} and
        Fraction(str(data['chance_level']))==Fraction(3,4))
    if not require_ring:raise ValueError('Unsupported circular-front parameters')
    cost=net['edge_costs']
    if cost['encoding']!='symmetric_cycle_plus_distance' or type(cost['other_arc_base']) is not int or cost['other_arc_base']<=0:
        raise ValueError('Unsupported non-neighbour edge costs')
    if any(len(cost[k])!=n or any(type(x) is not int or x<=0 for x in cost[k]) for k in ('spokes','neighbours')):
        raise ValueError('Invalid cycle edge costs')
    if type(cost['depot_satellite']) is not int or cost['depot_satellite']<=0:raise ValueError('Invalid trunk cost')
    # Each customer is low in L=3n/4+1 consecutive equiprobable weather states.
    # For cyclic separation d in [1,n/2], intersection size is
    # max(0,L-d)+max(0,L-(n-d)). This is >=3n/4 exactly when d=1.
    # Three low demands already exceed second-echelon capacity. Each feasible
    # first-echelon tree can therefore contain at most one route with 1-2 stops.
    average=2*n-weather['low_window']; upper=2*average
    rhs=ceil(n*Fraction(average,upper))
    return n,rhs,cost


