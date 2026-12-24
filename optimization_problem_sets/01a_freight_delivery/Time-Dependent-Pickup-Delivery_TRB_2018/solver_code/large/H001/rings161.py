"""Circular reassignment of one occupied order per changed vehicle.
Unlike a path beginning with a release, the final receiver in a cycle returns
the job required by the first carrier. New unassigned jobs remain exclusive.
"""
from improve161 import *
@njit(cache=True)
def rings(init,rows,owner,anchor,ext,gain,shadow,roots,width,levels,seed):
    np.random.seed(seed)
    # Alternatives are encountered in descending original route profit.
    # A carrier must omit the item handed over and acquire exactly one item
    # owned elsewhere. Additional withdrawals or free jobs are permitted.
    edges=np.full((n,n),-1,dtype=np.int32)
    free=np.zeros((len(rows),11),dtype=np.int64)
    stamp=np.full(n,-1,dtype=np.int64)
    for r in range(len(rows)):
        if ext[r]!=1 or gain[r] < -25:continue
        k=anchor[r];new=-1
        for j in range(1,rows[r,0]+1):
            x=rows[r,j]
            if x>=n:continue
            stamp[x]=r
            if owner[x]==36:free[r,x//60]|=np.int64(1)<<(x%60)
            elif owner[x]!=k:new=x
        if new<0:continue
        for j in range(1,init[k,0]+1):
            old=init[k,j]
            if old>=n or stamp[old]==r:continue
            if edges[old,new]<0:edges[old,new]=r
    neighbors=np.zeros((n,n),dtype=np.int16);size=np.zeros(n,dtype=np.int32)
    promising=np.full(n,-1e5)
    for x in range(n):
        for y in range(n):
            r=edges[x,y]
            if r<0:continue
            adjusted=gain[r]+shadow[x]-shadow[y]
            if adjusted < -10.:continue
            neighbors[x,size[x]]=y;size[x]+=1
            promising[x]=max(promising[x],adjusted+.45*np.random.random())
    p=np.argsort(-promising)
    best=1e-7;record=np.full(levels,-1,dtype=np.int64)
    v=np.empty((n,width));w=v.copy()
    used=np.zeros((n,width),dtype=np.int64);nextused=used.copy()
    jobs=np.zeros((n,width,11),dtype=np.int64);nextjobs=jobs.copy()
    path=np.full((n,width,levels),-1,dtype=np.int64);nextpath=path.copy()
    for i0 in range(min(n,roots)):
        start=p[i0]
        if promising[start]<0:break
        v.fill(-1e6);v[start,0]=0.
        used[start,0]=0;jobs[start,0,:]=0
        for h in range(levels):
            w.fill(-1e6);total=0
            for x in range(n):
                if size[x]==0:continue
                for j in range(width):
                    if v[x,j]<-1.e5:continue
                    current=used[x,j]|(np.int64(1)<<owner[x])
                    for t in range(size[x]):
                        y=neighbors[x,t];r=edges[x,y]
                        if y!=start and (h+1>=levels or current&(np.int64(1)<<owner[y])):continue
                        new=v[x,j]+gain[r]
                        if new+shadow[start]-shadow[y]<-8:continue
                        if y==start and new<=best:continue
                        ok=True
                        for bit in range(11):
                            if free[r,bit]&jobs[x,j,bit]:ok=False;break
                        if not ok:continue
                        if y==start:
                            best=new;record.fill(-1)
                            for z in range(h):record[z]=path[x,j,z]
                            record[h]=r
                            continue
                        slot=0
                        for z in range(width):
                            if w[y,z]>-1.e5 and nextused[y,z]==current:slot=z;break
                            if w[y,z]<w[y,slot]:slot=z
                        if w[y,slot]+1e-9>=new:continue
                        total+=1;w[y,slot]=new;nextused[y,slot]=current
                        for bit in range(11):nextjobs[y,slot,bit]=jobs[x,j,bit]|free[r,bit]
                        for z in range(h):nextpath[y,slot,z]=path[x,j,z]
                        nextpath[y,slot,h]=r
            if total==0:break
            v,w=w,v;used,nextused=nextused,used
            jobs,nextjobs=nextjobs,jobs;path,nextpath=nextpath,path
    return record[record>=0],best if best>1e-7 else 0.

