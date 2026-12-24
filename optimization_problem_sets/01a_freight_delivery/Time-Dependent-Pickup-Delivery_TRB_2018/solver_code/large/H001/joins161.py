"""Resource labels for joining independently priced route segments.
A left label ends after service. A right label starts before service. Both
record the EXACT set of orders in the vehicle at the interface.
"""
from improve161 import *
@njit(cache=True)
def split_archive(src,price,D):
    # state = base-661 encoding of the sorted open IDs (+1), padded with zeros.
    # At most three items can be carried since every demand is at least 2.
    M=len(src)*36
    states=np.empty(M,dtype=np.int64);locs=np.empty((M,2),dtype=np.int32)
    label=np.empty((M,7));cnt=0
    early=np.empty(W);late=np.empty(W);load=np.empty(W,dtype=np.int64)
    for k in range(len(src)):
        m=int(src[k,0]);seq=np.full(W,N,dtype=np.int64)
        seq[1:m+1]=src[k,1:m+1]
        ret=envelope(seq,m,early,late,load)
        inhand=np.zeros(3,dtype=np.int64)
        total=0.;full=0.
        for h in range(1,m+1):
            x=seq[h]
            if x<n:total+=profit[x]-price[x];full+=profit[x]
        score=0.;actual=0.
        for h in range(1,m):
            x=seq[h]
            if x<n:
                score+=profit[x]-price[x];actual+=profit[x]
                for b in range(3):
                    if inhand[b]==0:inhand[b]=x+1;break
            else:
                for b in range(3):
                    if inhand[b]==x-n+1:inhand[b]=0;break
            if h<3 or h>m-3 or early[h]>93:continue
            aa=min(inhand[0],inhand[1],inhand[2]);cc=max(inhand[0],inhand[1],inhand[2])
            bb=inhand[0]+inhand[1]+inhand[2]-aa-cc
            states[cnt]=(aa*661+bb)*661+cc
            locs[cnt,0]=k;locs[cnt,1]=h
            label[cnt,0]=early[h];label[cnt,1]=late[h+1]
            label[cnt,2]=score;label[cnt,3]=total-score
            label[cnt,4]=actual;label[cnt,5]=full-actual;label[cnt,6]=ret
            cnt+=1
    return states[:cnt],locs[:cnt],label[:cnt]
def distinct(src,locs,left):
    k=locs[:,0];cut=locs[:,1]
    t=np.arange(1,39)[None,:]
    if left:z=np.where(t<=cut[:,None],src[k,1:39]+1,0)
    else:
        pos=t+cut[:,None];m=src[k,0,None]
        z=np.where(pos<=m,src[k[:,None],np.minimum(38,pos)]+1,0)
    # Use exact sequence bytes to identify duplicates, independent of objective.
    keys=np.ascontiguousarray(z).view('V76').ravel()
    return np.unique(keys,return_index=True)[1]
def shortlist(src,states,locs,label,left,rng,slope,noise):
    i=distinct(src,locs,left)
    # Keep temporal diversity within each open set and retain some representatives
    # with lower prices. Windows and real return costs are propagated after joining.
    t=label[i,0 if left else 1];state=states[i]
    merit=label[i,2]-slope*t if left else label[i,3]+slope*t-.36*label[i,6]
    merit+=rng.gumbel(0,noise,len(i))+3.*(locs[i,0]<36)
    group=state*20+np.clip(np.floor(t/11),0,19).astype(np.int64)
    order=np.lexsort((-merit,group))
    keys=group[order]
    first=np.r_[True,keys[1:]!=keys[:-1]]
    rank=np.arange(len(order))-np.maximum.accumulate(np.where(first,np.arange(len(order)),0))
    out=i[order[rank<np.where(state[order]==0,285,np.where(state[order]<=660,24,12))]]
    return out
@njit(cache=True)
def merge_archive(src,states,locs,label,P,S,lo_ix,hi_ix,D,fee,tolerance):
    out=np.zeros((len(P)*2,40),dtype=np.int16)
    priority=np.zeros(len(out));cnt=0;linked=0;occupied_links=0
    visited=np.full(n,-1,dtype=np.int32)
    for j in range(len(P)):
        p=P[j];a0=locs[p,0];a1=locs[p,1];u=src[a0,a1]
        for t in range(1,a1+1):
            if src[a0,t]<n:visited[src[a0,t]]=j
        winners=np.full(2,-1,dtype=np.int64)
        costs=np.full(2,-1.e6)
        for sj in range(lo_ix[j],hi_ix[j]):
            qid=S[sj]
            if p==qid:continue
            b0=locs[qid,0];b1=locs[qid,1];m=src[b0,0]
            if a1+m-b1>38:continue
            h=label[p,0]+D[u,src[b0,b1+1]]
            if h>label[qid,1]+1.e-9:continue
            ok=True
            for t in range(b1+1,m+1):
                x=src[b0,t]
                if x<n and visited[x]==j:ok=False;break
                if h>hi[x]+1.e-8:ok=False;break
                h=serve(x,h)
                if t<m:h+=D[x,src[b0,t+1]]
            if not ok:continue
            T=timeof(h+D[src[b0,m],N])
            if T>100.+1.e-8:continue
            adjusted=label[p,2]+label[qid,3]-.36*T-2.3-fee
            if adjusted < -tolerance:continue
            linked+=1
            if states[p]:occupied_links+=1
            for o in range(2):
                val=adjusted if o==0 else adjusted*.35+.65*(label[p,4]+label[qid,5]-.36*T)
                if val>costs[o]:costs[o]=val;winners[o]=qid
        for o in range(2):
            qid=winners[o]
            if qid<0 or (o and winners[0]==qid):continue
            b0=locs[qid,0];b1=locs[qid,1];m=src[b0,0];leng=a1+m-b1
            out[cnt,0]=leng
            out[cnt,1:a1+1]=src[a0,1:a1+1]
            out[cnt,a1+1:leng+1]=src[b0,b1+1:m+1]
            priority[cnt]=costs[0];cnt+=1
    return out[:cnt],priority[:cnt],linked,occupied_links
def join_columns(init,rows,values,req,price,fee,rng,seed,tolerance=5.5):
    rank=values-req.T@price
    # Select parents by independent reduced gain, retain every incumbent.
    merit=rank+rng.gumbel(0,2.0,len(rows))
    wanted=min(len(rows),10500)
    take=np.argpartition(-merit,wanted-1)[:wanted]
    src=np.vstack((init,rows[take]))
    states,locs,label=split_archive(src,price,D)
    slope=rng.uniform(.9,1.28);noise=rng.uniform(.4,1.9)
    P=shortlist(src,states,locs,label,True,rng,slope,noise)
    S=shortlist(src,states,locs,label,False,rng,slope,noise)
    assert np.all(np.diff(states[S])>=0)
    start=np.searchsorted(states[S],states[P]);end=np.searchsorted(states[S],states[P],side='right')
    new,priority,linked,occupied=merge_archive(src,states,locs,label,P,S,start,end,D,fee,tolerance)
    if len(new)>24000:new=new[np.argpartition(-priority,23999)[:24000]]
    print('join scans',len(P),len(S),'pairs',int((end-start).sum()),'eligible',linked,
          'carrying across cut',occupied,'retained',len(new),flush=True)
    return new

