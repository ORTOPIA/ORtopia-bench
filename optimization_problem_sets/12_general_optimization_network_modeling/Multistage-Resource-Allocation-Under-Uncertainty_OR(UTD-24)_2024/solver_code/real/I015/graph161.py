"""Sparse event replay for exact opening and anonymous signature toggles."""
import os,sys
from pathlib import Path
RUN=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
for name in ('MKL_NUM_THREADS','OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','NUMBA_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[name]='1'
os.environ['NUMBA_CACHE_DIR']=str(RUN/'jitcache')
sys.path.insert(0,str(RUN.parent))
from load82 import *
from optimize82 import njit,chains,push,pop
import time,base64
from collections import namedtuple
NKEY=4*16*256
Day=namedtuple('Day','f s a mate link first sibling where pre actions')
Work=namedtuple('Work','mark queued heap touched changes counts sig')
def scratch(n,m):
    return Work(np.zeros(n,np.int64),np.zeros(n,np.int64),np.empty(n,np.int32),np.zeros(m+1,np.int64),
                np.empty((m+1,2),np.int32),np.zeros(4,np.int32),np.empty(4,np.int32))

def save(name,record):
    dest=RUN/name
    tmp=dest.with_suffix('.tmp')
    tmp.write_text(json.dumps(record,ensure_ascii=False,indent=None if 'candidate' in name else 2),'utf8')
    tmp.replace(dest)

@njit(cache=True,inline='always')
def ok(flag,mate,actions,mark,token):
    return flag&9!=1 or ((actions[mate]!=0)!=(mark[mate]==token))

@njit(cache=True,inline='always')
def allowed(kind,count,stock,mask):
    if count==0 or count>stock:return False
    if count>=16 or stock>255:return True
    return mask[(kind*16+count)*256+stock]==0

@njit(cache=True,inline='always')
def lone(i,x,y,f,a,mate,actions,mark,token,mask):
    b=f[i];ct=(b>>1)&1
    if b&1:
        resource=int(a[i])-x-y
        take=ok(b,mate[i],actions,mark,token) and allowed(ct+2,1,resource,mask)
        v=1 if take else 0
    else:
        resource=y if ct else x
        take=allowed(ct,1,resource,mask)
        v=-1 if take else 0
    if ct:y+=v
    else:x+=v
    return x,y,take,resource

@njit(cache=True)
def group(i,x,y,f,a,mate,sibling,actions,mark,token,mask,counts,sig):
    counts[:]=0
    k=i
    while k>=0:
        b=f[k]
        if ok(b,mate[k],actions,mark,token):
            counts[(b&1)*2+((b>>1)&1)]+=1
        k=sibling[k]
    free=np.int64(a[i])-x-y
    for j in range(4):
        q=x if j==0 else (y if j==1 else free)
        m=counts[j]
        sig[j]=(j*16+m)*256+q if 0<m<16 and m<=q<=255 else -1
        if not allowed(j,m,q,mask):counts[j]=0
        if j==2:free-=counts[2]
    return x+counts[2]-counts[0],y+counts[3]-counts[1]

@njit(cache=True)
def dense(d,stocks,head,mask,w,roots):
    f,s,a,mate,link,first,sibling,where,pre,actions=d
    mark,queued,heap,touched,changes,counts,sig=w
    n=len(f)
    actions[:]=0
    nr=0
    for i in range(n):
        b=f[i]
        if not b&4 or head[i]!=i:continue
        u=s[i]
        x,y=stocks[u,0],stocks[u,1]
        pre[i,0]=x
        pre[i,1]=y
        if sibling[i]<0:
            x,y,take,q=lone(i,x,y,f,a,mate,actions,mark,-1,mask)
            actions[i]=take
            if len(roots) and 1<=q<=255 and ok(b,mate[i],actions,mark,-1):
                kind=(b&1)*2+((b>>1)&1)
                roots[nr,0]=(kind*16+1)*256+q
                roots[nr,1]=i
                nr+=1
        else:
            x,y=group(i,x,y,f,a,mate,sibling,actions,mark,-1,mask,counts,sig)
            k=i
            while k>=0:
                fl=f[k];j=(fl&1)*2+((fl>>1)&1)
                actions[k]=counts[j]>0 and ok(fl,mate[k],actions,mark,-1)
                k=sibling[k]
            if len(roots):
                for j in range(4):
                    if sig[j]>=0:
                        roots[nr,0]=sig[j];roots[nr,1]=i;nr+=1
        assert 0<=x and 0<=y and x+y<=stocks[u,2]
        stocks[u,0]=x
        stocks[u,1]=y
    loss=0
    for i in range(n):
        if f[i]&9!=1 or actions[mate[i]]:loss+=1-actions[i]
    return loss,nr

@njit(cache=True)
def delta_loss(d,w,mask,token,ops,roots,commit):
    # A positive gain is a reduction in the number of lost tickets.
    f,s,a,mate,link,first,sibling,where,pre,actions=d
    mark,queued,heap,touched,changes,counts,sig=w
    nh=0
    for h in range(len(ops)):
        u=where[ops[h,0]]
        i=first[u]
        if i<0: continue
        touched[u]=token
        changes[u,0]=np.int64(pre[i,0])+ops[h,1]
        changes[u,1]=np.int64(pre[i,1])+ops[h,2]
        nh=push(heap,queued,nh,i,token)
    for h in range(len(roots)):
        nh=push(heap,queued,nh,roots[h],token)
    gain=0
    while nh:
        i,nh=pop(heap,nh)
        u=s[i]
        if touched[u]!=token:
            x,y=np.int64(pre[i,0]),np.int64(pre[i,1])
            touched[u]=token
        else:
            x,y=np.int64(changes[u,0]),np.int64(changes[u,1])
        if commit:pre[i,0]=x;pre[i,1]=y
        one=sibling[i]<0
        take=False
        if one:
            x,y,take,q=lone(i,x,y,f,a,mate,actions,mark,token,mask)
        else:
            x,y=group(i,x,y,f,a,mate,sibling,actions,mark,token,mask,counts,sig)
        changes[u,0]=x;changes[u,1]=y
        j=link[i]
        if j>=0 and (x!=pre[j,0] or y!=pre[j,1]):nh=push(heap,queued,nh,j,token)
        else:touched[u]=0
        k=i
        while k>=0:
            fl=f[k]
            if not one:
                kind=(fl&1)*2+((fl>>1)&1)
                take=counts[kind]>0 and ok(fl,mate[k],actions,mark,token)
            if take!=actions[k]:
                if commit:actions[k]=take
                else:mark[k]=token
                if fl&1 or mate[k]<0:
                    gain+=1 if take else -1
                elif f[mate[k]]&4:
                    nh=push(heap,queued,nh,mate[k],token)
            k=sibling[k]
    return gain

@njit(cache=True)
def eval_options(d,w,mask,token,ops,roots):
    result=np.zeros(len(ops),np.int64)
    for h in range(len(ops)):
        result[h]=delta_loss(d,w,mask,token+h,ops[h:h+1],roots,False)
    return result

def data_init():
    h,z,_=open_data()
    rows,st,lookup,lim=opening(h,z)
    n=max(v['events'] for v in h['days'].values())
    w=scratch(n,max(map(len,rows.values())))
    return h,z,rows,st,lookup,lim,w

def graph_day(raw,key,plan,mask,index=False):
    h,z,rows,st,lookup,lim,w=raw
    r=rows[key]
    f,s,a,l=events(z,key,h)
    n=len(f)
    check(a.max()<=255 and r[:,3].max()<=255)
    mate,link,head,sibling,first=chains(f,s,a,l,len(r))
    # Outbound tickets schedule the head of their linked return group.
    dep=np.flatnonzero((f&1==0)&(mate>=0))
    eligible=dep[f[mate[dep]]&4!=0]
    mate[eligible]=head[mate[eligible]]
    where=(lookup[key]+1).astype(np.int32)
    stocks=np.vstack([np.zeros(3,np.int64),r[:,1:4]])
    stocks[where,:2]+=plan
    d=Day(f,s,a.astype(np.uint8),mate,link,first,sibling,where,
          np.zeros((n,2),np.uint8),np.zeros(n,np.uint8))
    roots=np.empty((n if index else 0,2),np.int32)
    loss,nr=dense(d,stocks,head,mask,w,roots)
    return d,loss,roots[:nr]

def bytestr(actions):
    return base64.b64encode(np.packbits(actions,bitorder='little').tobytes()).decode('ascii')

def start_candidate(st):
    src=RUN/'candidate.json'
    if not src.is_file():src=RUN.parent/'candidate.json'
    payload=json.loads(src.read_bytes())
    a=payload['decisions']['allocation']
    plan=np.zeros((len(st),2),np.int64)
    if a:plan[np.searchsorted(st,[r[0] for r in a])]=[r[1:] for r in a]
    mask=np.zeros(NKEY,np.uint8)
    if src.parent==RUN:
        setup=json.loads((RUN/'setup.json').read_bytes())
        mask[setup['reject_keys']]=1
    return payload,plan,mask

def validate(plan,lim):
    check(np.all(plan.sum(axis=0)==0) and np.all(plan+lim[:,:2]>=0) and np.all(plan.sum(axis=1)<=lim[:,2]))
    check(int(np.maximum(plan,0).sum())<=3391)

def publish(st,lim,plan,mask,actions,total,stage):
    if (RUN/'public_kernel_verification.json').exists():
        raise RuntimeError('Existing verified candidate is frozen. Use a new output subdirectory.')
    validate(plan,lim)
    payload=dict(instance_id='I015',decisions=dict(
        allocation=[[int(u),int(x),int(y)] for u,(x,y) in zip(st,plan) if x or y],actions=actions))
    setup=dict(reject_keys=np.flatnonzero(mask).tolist(),loss=int(total),stage=stage,
               moved=int(np.maximum(plan,0).sum()),station_count=len(payload['decisions']['allocation']))
    save('candidate.json',payload)
    setup['sha256']=sha256((RUN/'candidate.json').read_bytes()).hexdigest()
    save('setup.json',setup)
    print('PUBLISHED',setup,flush=True)
    pg=json.loads((RUN/'progress.json').read_bytes())
    pg.update(candidate='candidate.json',candidate_details=setup,status='Internal complete replay saved, original independent replay pending.')
    save('progress.json',pg)

