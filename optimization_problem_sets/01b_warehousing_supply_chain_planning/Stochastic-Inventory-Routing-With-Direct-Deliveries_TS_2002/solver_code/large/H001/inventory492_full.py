"""Bellman bounds for the full original infinite-horizon fleet problem on all reachable states."""
from fractions import Fraction as F
import math
import numpy as np
from inventory492 import feasible_routes,scenarios


class System:
    def __init__(self,d):
        self.d=d;n=len(d['trip']);self.n=n;self.N=N=3**n
        self.ids=np.arange(N,dtype='i4');self.pows=[3**i for i in range(n)]
        self.x=[self.ids//p%3 for p in self.pows];self.start=sum(x*p for x,p in zip(d['initial'],self.pows))
        law=scenarios(d);self.W=W=sum(w for _,w in law);self.gamma=F(d['discount'])
        self.trans=[];stage=np.zeros(N,'i8');charges=np.zeros(N,'i8')
        self.limit=math.ceil(sum(2*(abs(s-c)+h+p) for s,c,h,p in zip(d['sale'],d['trip_cost'],d['holding'],d['penalty']))/(1-self.gamma))
        for i,xx in enumerate(self.x):
            due=d['sale'][i]-d['trip_cost'][i];charges+=due*xx;stage+=W*(due-d['holding'][i])*xx
        for masses,w in law:
            nxt=self.ids.copy()
            for i,v in enumerate(masses):
                if v:
                    nxt-=self.pows[i]*np.minimum(self.x[i],v)
                    stage-=w*d['penalty'][i]*np.maximum(v-self.x[i],0)
            self.trans.append((nxt,w))
        self.raw=stage;self.charge=charges;self.den=W*self.gamma.denominator
        self.moves=[]
        for a in feasible_routes(d):
            if not any(a):continue
            valid=np.ones(N,bool)
            for i,k in enumerate(a):
                if k:valid&=self.x[i]<=2-k
            ids=self.ids[valid];self.moves.append((ids,sum(k*p for k,p in zip(a,self.pows))))

    def h(self,v,S):
        # A single action's expected original reward plus its true continuation,
        # scaled by the common positive integer S*W*denominator(discount).
        safe=(int(np.max(np.abs(self.raw)))*S*self.gamma.denominator+
              max(abs(int(v.min())),abs(int(v.max())))*self.W*self.gamma.numerator)<2**62
        typ='i8' if safe else object
        v=v.astype(typ,copy=False)
        score=self.raw.astype(typ)*S*self.gamma.denominator
        for y,w in self.trans:score+=v[y]*(w*self.gamma.numerator)
        return score

    def best(self,score,policy):
        src=score
        choice=self.ids
        for _ in range(self.d['vehicles']):
            val=src.copy()
            if policy:idx=choice.copy()
            for where,dist in self.moves:
                target=where+dist;v=src[target]
                if policy:
                    found=(v>val[where])|((v==val[where])&(choice[target]<idx[where]))
                    ids=where[found];val[ids]=v[found];idx[ids]=choice[target[found]]
                else:val[where]=np.maximum(val[where],v)
            src=val
            if policy:choice=idx
        return src,choice if policy else None

    def update(self,l,h,S):
        hl=self.h(l,S);hh=self.h(h,S)
        first,p=self.best(hl,True);second,_=self.best(hh,False)
        cost=self.charge.astype(first.dtype)*S
        lo=first//self.den-cost;hi=-((-second)//self.den)-cost
        if np.any(lo<l) or np.any(hi>h) or np.any(lo>hi):raise ValueError('Lost full-system Bellman bounds')
        return lo,hi,p

    def global_policy(self,l,h,policy,S):
        from inventory492_verify import fleet
        lower=self.h(l,S)[policy].reshape((3,)*self.n);upper=self.h(h,S).reshape((3,)*self.n)
        ids=self.ids.reshape((3,)*self.n);pol=policy.reshape((3,)*self.n)
        suspect=np.zeros((3,)*self.n,bool)
        for counts in fleet(self.d):
            a=tuple(slice(0,3-k) for k in reversed(counts));b=tuple(slice(k,3) for k in reversed(counts))
            suspect[a]|=(pol[a]!=ids[b])&(lower[a]<upper[b])
        return int(suspect.sum())


def encode(lo,hi,policy,S):
    def words(x):
        # Two's complement fixed-width words preserve arbitrarily refined values
        # in a non-pickled, portable array.
        k=(max(abs(int(x.min())),abs(int(x.max()))).bit_length()+32)//32
        if k<=1:return np.asarray(x,dtype='i4').view('u4')[None,:]
        if k<=2:
            native=np.asarray(x,dtype='<i8');return native.view('<u4').reshape(-1,2).T.copy()
        nums=x.astype(object,copy=False);rows=[]
        for j in range(k):rows.append(np.asarray((nums>>(j*32)) & 0xffffffff,dtype='<u4'))
        return np.stack(rows)
    return dict(scale_bits=np.array([S.bit_length()-1],'<i4'),lower=words(lo),gap=words(hi-lo),destination=policy.astype('<i4'))


def decode(parts):
    def vec(a):
        if a.dtype.str!='<u4' or a.ndim!=2 or len(a)==0:raise ValueError('Invalid integer certificate')
        if len(a)==1:return a[0].view('<i4').astype('i8')
        if len(a)==2:
            return np.ascontiguousarray(a.T).view('<i8').ravel()
        v=a[-1].view('<i4').astype(object)
        for row in a[-2::-1]:v=v*(1<<32)+row.astype(object)
        return v
    bits,=parts['scale_bits'];lo=vec(parts['lower']);gap=vec(parts['gap']);policy=parts['destination']
    if not 0<=bits<=4096 or policy.dtype.str!='<i4' or np.any(gap<0):raise ValueError('Invalid inventory bound encoding')
    return lo,lo+gap,policy,1<<int(bits)
