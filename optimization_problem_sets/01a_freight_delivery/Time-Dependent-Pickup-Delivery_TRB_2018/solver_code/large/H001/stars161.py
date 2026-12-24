"""Reassign one route and simultaneously replace each affected donor route.
The center can borrow multiple orders from multiple donors. A donor may take
orders released by the center, plus jobs unused by the current portfolio.
"""
from improve161 import *
@njit(cache=True)
def request_bits(rows):
    mask=np.zeros((len(rows),11),dtype=np.int64)
    for r in range(len(rows)):
        for j in range(1,rows[r,0]+1):
            x=rows[r,j]
            if x<n:mask[r,x//60]|=np.int64(1)<<(x%60)
    return mask
@njit(inline='always')
def collides(bits,r,occupied):
    for i in range(11):
        if bits[r,i]&occupied[i]:return True
    return False
@njit(cache=True)
def star(init,rows,values,base,owner,anchor,mask,bits,maxdonors,depth,seed):
    # Rows sorted by nonincreasing profit. Bucket (x,h) contains high-value
    # replacements omitting owned request x, drawing other work only from h
    # and from the unassigned pool. h=36 means no occupied work was taken.
    slots=np.full((n,37,depth),-1,dtype=np.int32)
    lengths=np.zeros((n,37),dtype=np.int16)
    for r in range(len(rows)):
        k=anchor[r]
        other=mask[r]&~(1<<k)
        if other & (other-1):continue
        h=36
        if other:
            for j in range(1,rows[r,0]+1):
                u=rows[r,j]
                if u<n and owner[u]<36 and owner[u]!=k:h=owner[u];break
        for j in range(1,init[k,0]+1):
            x=init[k,j]
            if x>=n or bits[r,x//60]&(np.int64(1)<<(x%60)):continue
            p=lengths[x,h]
            if p<depth:
                slots[x,h,p]=r;lengths[x,h]+=1
    used=np.zeros(11,dtype=np.int64);donors=np.zeros(36,dtype=np.int64)
    req=np.zeros(36,dtype=np.int64);chosen=np.full(36,-1,dtype=np.int64)
    best=0.;solution=np.full(36,-1,dtype=np.int64)
    for r in range(len(rows)):
        k=anchor[r]
        delta=values[r]-base[k]
        if delta < -27:continue
        other=mask[r]&~(1<<k)
        if other==0:
            if delta>best+1e-8:
                best=delta;solution.fill(-1);solution[k]=r
            continue
        # Pick the least-supplied transferred job from each donor as its lookup key.
        seen=0;number=0;possible=True
        for j in range(1,rows[r,0]+1):
            x=rows[r,j]
            if x>=n:continue
            d=owner[x]
            if d==k or d==36:continue
            if lengths[x,k]+lengths[x,36]==0:possible=False;break
            if seen&(1<<d):
                y=req[d]
                if lengths[x,k]+lengths[x,36]<lengths[y,k]+lengths[y,36]:req[d]=x
            else:
                seen|=1<<d;donors[number]=d;req[d]=x;number+=1
                if number>maxdonors:possible=False;break
        if not possible:continue
        upper=delta
        for p in range(number):
            d=donors[p];x=req[d]
            a0=slots[x,36,0];a1=slots[x,k,0]
            b0=values[a0] if a0>=0 else -1.e6
            b1=values[a1] if a1>=0 else -1.e6
            upper+=max(b0,b1)-base[d]
        if upper<=best+1e-8:continue
        for turn in range(min(3,number)):
            for col in range(11):used[col]=bits[r,col]
            total=delta
            for t in range(number):
                p=t if turn==0 else (number-1-t if turn==1 else (seed+t)%number)
                d=donors[p];x=req[d]
                resp=-1;gain=-1.e6
                for side in range(2):
                    h=36 if side==0 else k
                    for z in range(lengths[x,h]):
                        alt=slots[x,h,z]
                        if values[alt]<=gain:break
                        if collides(bits,alt,used):continue
                        resp=alt;gain=values[alt];break
                if resp<0:total=-1.e8;break
                for col in range(11):used[col]|=bits[resp,col]
                chosen[d]=resp;total+=gain-base[d]
            if total>best+1e-8:
                best=total;solution.fill(-1);solution[k]=r
                for p in range(number):
                    d=donors[p];solution[d]=chosen[d]
    return solution,best



