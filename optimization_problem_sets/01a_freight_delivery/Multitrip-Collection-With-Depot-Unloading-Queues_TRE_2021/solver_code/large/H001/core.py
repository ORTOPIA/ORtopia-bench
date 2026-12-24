from verify import *
from numba import njit
info,a=load()
n=len(a['demand']);d=a['distance'];q=a['demand']
xy=7*a['coordinates'][:n];drive=a['drive'];early=a['early'];late=a['late'];service=a['service']
rec=json.loads((OLD/'nested.json').read_bytes())
b=np.array(rec['prices'])/rec['scale']
@njit(cache=False)
def record(route,drive,early,late,service,d,q):
    n=len(q);prev=n;dur=0;earliest=0;deadline=10000;load=0;cost=0.;invalid=False
    for i in route:
        if i<0:break
        load+=q[i];dur+=int(drive[prev,i]);cost+=d[prev,i]
        earliest=max(earliest,early[i]-dur)
        if earliest+dur>late[i]:invalid=True
        deadline=min(deadline,late[i]-dur)
        dur+=service[i];prev=i
    dur+=int(drive[prev,n]);cost+=d[prev,n]
    if invalid:return 600,deadline,dur,(load+5)//6,cost
    return (earliest+dur+5)//6,deadline,dur,(load+5)//6,cost
@njit(cache=False)
def bundle(routes,drive,early,late,service,d,q):
    m=len(routes)
    data=np.empty((m,4),dtype=np.int64)
    cost=np.empty(m)
    for i in range(m):
        r,t,h,w,z=record(routes[i],drive,early,late,service,d,q)
        data[i,0]=r;data[i,1]=t;data[i,2]=h;data[i,3]=w;cost[i]=z
    return data,cost
def attrs(routes):
    return bundle(np.asarray(routes,dtype='int64'),drive,early,late,service,d,q)
def read(p):
    s=json.loads(Path(p).read_bytes())['decisions']
    routes=[];slots=[]
    for t,i in enumerate(s['first']):
        if i<0:continue
        v=[]
        while i>=0:v.append(i);i=s['next_customer'][i]
        routes.append(v+[-1]*(13-len(v)));slots.append(t)
    return np.array(routes,dtype='int64'),np.array(slots,dtype='int64')
def packet(routes,times):
    data,cost=attrs(routes)
    s={k:[-1]*506 for k in ('first','last')}
    s['next_customer']=[-1]*n;s['departure']=[0]*506;s['duration']=[0]*506
    for row,(r,dl,h,w),u in zip(routes.tolist(),data.tolist(),times.tolist()):
        v=[i for i in row if i>=0]
        for i,j in zip(v,v[1:]):s['next_customer'][i]=j
        s['first'][u]=v[0];s['last'][u]=v[-1];s['duration'][u]=w;s['departure'][u]=min(6*u-h,dl)
    return dict(instance_sha256=TASK['hashes'][0],array_sha256=TASK['hashes'][1],decisions=s)
@njit(cache=False)
def edf(data,mode):
    # Prioritize trips with earliest last departure among all available unloads.
    # Before the common window, the more flexible trips are left for later.
    R=len(data)
    left=np.argsort(data[:,0])
    t=0;nexti=0;num=0
    heap=np.empty(R,dtype=np.int64)
    key=np.empty(R,dtype=np.int64)
    slots=np.full(R,-1,dtype=np.int64)
    events=np.zeros(507,dtype=np.int64)
    defer=np.empty(6,dtype=np.int64);held=0
    for i in range(R):
        key[i]=data[i,1]+(data[i,3]*4 if mode&1 else 0)
    for step in range(R):
        if not num:t=max(t,data[left[nexti],0])
        while nexti<R and data[left[nexti],0]<=t:
            j=left[nexti];nexti+=1
            p=num;num+=1
            while p>0:
                par=(p-1)//2
                if key[heap[par]]<=key[j]:break
                heap[p]=heap[par];p=par
            heap[p]=j
        i=heap[0];num-=1
        if num:
            j=heap[num];p=0
            while 2*p+1<num:
                child=2*p+1
                if child+1<num and key[heap[child+1]]<key[heap[child]]:child+=1
                if key[j]<=key[heap[child]]:break
                heap[p]=heap[child];p=child
            heap[p]=j
        w=data[i,3]
        if mode>=2 and 6*t-data[i,1]>(48 if mode==2 else 60) and held<2:
            defer[held]=i;held+=1;continue
        dep=min(t*6-data[i,2],data[i,1])
        slots[i]=t;t+=w
        if dep<0 or t>506:return False,slots
        events[dep//6]+=1;events[t]-=1
    for k in range(held):
        i=defer[k];slots[i]=t
        dep=min(t*6-data[i,2],data[i,1]);t+=data[i,3]
        if dep<0 or t>506:return False,slots
        events[dep//6]+=1;events[t]-=1
    busy=0
    for h in range(507):
        busy+=events[h]
        if busy>5:return False,slots
    return True,slots
