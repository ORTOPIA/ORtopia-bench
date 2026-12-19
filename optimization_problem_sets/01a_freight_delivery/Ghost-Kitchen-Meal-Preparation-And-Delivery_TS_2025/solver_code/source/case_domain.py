"""Independent exact reference for the two-wave, first-period commitment profile."""


from fractions import Fraction as F

def require(t,m):
    if not t:raise ValueError(m)
def u(v):
    q=F(str(v))*8
    require(q.denominator==1,'Expected exact eighth-period arithmetic')
    return q.numerator
def setup(x):
    S=x['sets'];I=S['orders'];fs=S['food_types'];cs=S['cooks'];vs=S['vehicles'];cm=x['resources']['cooks_by_food_type']
    require(len(fs)==len(cs)==len(vs)==2 and all(len(set(k))==len(k) for k in (I,fs,cs,vs)),'resource cardinalities')
    require(set(fs)==set(cm) and all(len(cm[f])==1 for f in fs) and {cm[f][0] for f in fs}==set(cs),'cook partition')
    A=x['orders'];release={i:u(t) for i,t in A['placement_time'].items()}
    require(all(set(k)==set(I) for k in A.values()) and set(A)=={'placement_time','location','food_type','preparation_time'},'order schema')
    require(all(type(p)==int and p==1 for p in A['preparation_time'].values()),'unit processing')
    require(x['depot_id']=='0' and x['initial_state']==[0,[],[],[],[],[],[]] and '0' not in I,'depot and initial state')
    T=x['operation_horizon'];tc=u(x['capture_horizon']);promise=u(x['delivery_promise'])
    require(type(T)==int and 1<T<=12 and 8<tc<16 and all(0<t<tc and t!=8 for t in release.values()),'two-wave time range')
    require(0<=promise<16-max(release.values())+8 and type(x['vehicle_capacity'])==int and x['vehicle_capacity']>=1,'promise/capacity')
    ids=set(I)|{'0'};tt={i:{j:u(v) for j,v in r.items()} for i,r in x['travel_times'].items()}
    require(set(tt)==ids and all(set(r)==ids for r in tt.values()) and all(v>=0 for r in tt.values() for v in r.values()),'travel schema')
    require(set(x['freshness'])==set(fs) and set(A['food_type'].values())<=set(fs),'food mapping')
    for i in I:
        require(0<=u(x['freshness'][A['food_type'][i]])-tt['0'][i]<8,'freshness forces integer dispatch at completion')
        require(all(tt[i][j]<=8 for j in I),'intercustomer bound for inactive A11')
    mass={};tree=x['stochastic_information']['histories']
    for row in tree:
        p=tuple(row['orders']);q=F(row['probability']['numerator'],row['probability']['denominator'])
        require(len(set(p))==len(p) and all(i in I for i in p) and all(release[i]<release[j] for i,j in zip(p,p[1:])) and p not in mass and q>0,'history')
        mass[p]=q
    if x.get('source_family')=='equivalent_meal_histories':
        require(sum(mass.values())==1 and {i for h in mass for i in h}==set(I) and all(not h or h[:-1] in mass for h in mass),'complete positive-probability prefix law')
    else:
        depth=max(map(len,mass));require(depth in (2,3,4) and sum(mass.values())==1 and len(mass)==2**(depth+1)-1 and {i for p in mass for i in p}==set(I),'full support')
        require(all((not p or p[:-1] in mass) and sum(len(r)==len(p)+1 and r[:-1]==p for r in mass)==(2 if len(p)<depth else 0) for p in mass),'complete binary prefix/stop law')
    require(all(tt['0'][i]>0 and tt[i]['0']>0 for i in I) and all(tt[i][i]==0 for i in tt),'positive depot travel and zero diagonal')
    return S,cm,A,release,T,tc,promise,tt,mass
