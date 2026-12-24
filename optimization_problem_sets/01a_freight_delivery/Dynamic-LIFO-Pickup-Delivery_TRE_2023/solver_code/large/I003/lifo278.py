"""Release-aware partial commitment for a congested three-terminal system."""
import sys,hashlib,json,os,time
from pathlib import Path as P
from fractions import Fraction as F
from heapq import heappush,heappop
from collections import defaultdict
def run(rows,cut=10,shift=0,order=0,one=0,save=None,buffer=0,take=0,alpha=0,ey=0,duo=0,hard=0,stop=30):
    # rows: deadline relative to epoch, handling, unloading, site, quantity, index
    mobile=[[(0,i) for i in range(320)],[],[]]
    docks=[[(0,i) for i in range(k)] for k in (48,26,26)]
    pending=[];vals=[];km=0;sec=0
    
    for ep in sorted(rows):
        now=600*ep
        groups=[[],[]]
        for item in rows[ep]:groups[item[3]].append(item)
        blocks=pending;pending=[]
        for q,L in enumerate(groups):
            L.sort(key=lambda a:a[0]-order*(a[1]+a[2]))
            j=0
            while j<len(L):
                a=L[j];j+=1
                if j<len(L)and not(ep==0 and j<=cut or ep==1 and j<=one):
                    if ep<2 and j<take and buffer:
                        k=min(range(j,min(j+buffer,len(L))),key=lambda t:L[t][1]+L[t][2]+alpha*(L[t][0]-L[j][0]))
                        L[j],L[k]=L[k],L[j]
                    b=L[j];j+=1;pack=[a,b]
                else:pack=[a]
                load=8+sum(x[1]for x in pack);unload=8+sum(x[2]for x in pack)
                blocks.append((min(x[0]for x in pack)-shift*(load+unload),q+1,load,unload,pack))
        if ep<2 and (ey or duo):
            blocks.sort(key=lambda b:b[0]+(ey*b[1]+duo*(b[2]+b[3])) if b[0]>hard else b[0]-500)
        else:blocks.sort()
        late=0
        for bi,(due,dest,lp,ld,pack) in enumerate(blocks):
            # Select the first available vehicle after return travel.
            rt,loc=min((max(now,q[0][0])+delay,s) for s,(q,delay)in enumerate(zip(mobile,(0,136,170))) if q)
            if ep<stop and rt>=now+770:
                pending=[(cost-600,dd,pp,ll,[(x[0]-600,)+x[1:] for x in pa]) for cost,dd,pp,ll,pa in blocks[bi:]]
                break
            t,v=heappop(mobile[loc]);dp=max(now,t)
            ft,i=heappop(docks[0]);ps=max(ft,rt);pe=ps+lp;heappush(docks[0],(pe,i))
            ft,j=heappop(docks[dest]);ds=max(pe+68,ft);end=ds+ld;heappush(docks[dest],(end,j))
            heappush(mobile[dest],(end,v));distance=2+(0,4,5)[loc];km+=distance
            for x in pack:late+=max(0,end-now-x[0])
            if save:save(ep,pack,loc,dest,v,i,j,dp,rt,ps,pe,ds,end,distance)
        sec+=late;vals.append((late,len(blocks),end-now))
    assert not pending
    return km/320+sec/36,km,sec,vals

def construct(d,options=(8,14,8)):
    orders=d['orders'];fleet=d['vehicles'];gate=d['gate_seconds']
    assert len(fleet)==320 and all(v['capacity']==15 and v['available_seconds']==0 and v['location']=='h'for v in fleet)
    assert d['lambda']==100 and gate==8 and d['decision_seconds']==600 and d['dock_capacity']=={'h':48,'w':26,'e':26}
    rows=defaultdict(list);routes={v['id']:[] for v in fleet};ass={};comp={}
    for i,o in enumerate(orders):
        r=o['release_seconds'];assert r%600==0 and o['pickup']=='h'and o['delivery'] in ('e','w') and o['quantity']<=7
        rows[r//600].append((o['deadline_seconds']-r,o['load_seconds'],o['unload_seconds'],int(o['delivery']=='w'),o['quantity'],i))
    def write(ep,pack,loc,dest,v,i,j,dp,rt,ps,pe,ds,end,distance):
        truck=fleet[v]['id'];ids=[]
        for x in pack:
            o=orders[x[-1]];oid=o['id'];p=o['parent_id']
            assert oid not in ass and p not in comp and o['release_seconds']<=ep*600
            ids.append(oid);ass[oid]=dict(vehicle=truck,epoch=ep,completion_seconds=end);comp[p]=end
        r={'from':'hew'[loc],'epoch':ep,'departure_seconds':dp,'pickup':'h','delivery':'hew'[dest],'pickup_arrival':rt,
        'pickup_service_start':ps,'pickup_service_end':pe,'pickup_dock':i,'delivery_arrival':pe+68,'delivery_service_start':ds,
        'delivery_service_end':end,'delivery_dock':j,'distance_km':distance,'pickup_order':ids,'delivery_order':ids[::-1],'load':sum(x[4]for x in pack)}
        routes[truck].append(r)
    # 8 and 14 singleton candidates per destination in the first two release
    # waves, followed by compatible short partners among the next 8 orders.
    # For the first 30 releases, defer assignments whose first possible hub
    # arrival exceeds next epoch plus even the slower return time.
    c1,c2,b=options
    est,km,late,_=run(rows,c1,1,.85,c2,write,b,45,stop=30)
    result=dict(routes=routes,assignments=ass,parent_completion_seconds=comp,objective_value=est)
    assert len(ass)==len(comp)==len(orders)
    return result
def main():
    n,source,target,sec=sys.argv[1:]
    assert n=='P0278-large'
    f=P(source);data=f.read_bytes();h=hashlib.sha256(data).hexdigest()
    assert h=='681c19e60d47809db0b2a57a2c107f30b33c5c5766c653cbe9e6746bd2029d6e'
    d=json.loads(data);del data
    answer=construct(d['model_data'])
    sys.path.insert(0,str(P(os.environ['OR_PROBLEM'])/'solver_code'))
    from selected_model_check import check_plan
    report=check_plan(d,answer);assert report['passed']and abs(answer['objective_value']-report['recomputed_objective'])<1.e-6
    print(report,flush=True)
    P(target).write_text(json.dumps(answer,allow_nan=False,separators=(',',':')))
if __name__=='__main__':main()

