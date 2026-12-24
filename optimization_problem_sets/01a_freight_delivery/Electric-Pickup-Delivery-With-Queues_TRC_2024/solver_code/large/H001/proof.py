from init import *
from math import ceil
# Use a virtual depot with independent outgoing and incoming prices. Every
# active vehicle leaves and returns empty. Prefix and suffix before the
# first pickup / after the last delivery each carry twelve empty units.
def certify(pi,verbose=False):
 assert np.all(abs(pi[:,None]-pi[None,:])<=c)
 load=weight[pick]
 # Lower bound loaded distance by shortest possible charging detour.
 dc=c[np.ix_(cs,cs)]
 dist=np.where(dc<=B,dc,10**7)
 for k in range(len(cs)):dist=np.minimum(dist,dist[:,[k]]+dist[[k],:])
 minlength=dd.copy()
 for j in np.where(dd>B)[0]:
  s,t=site[pick[j]],site[drop[j]]
  first=c[s,cs];last=c[t,cs]
  minlength[j]=(np.where(first<=B,first,10**7)[:,None]+dist+np.where(last<=B,last,10**7)).min()
 assert minlength.max()<10**6
 adjust=(pi[site[pick]]-pi[site[drop]])@load
 base=load@minlength+adjust
 # Interior empty flow has cost at least potential increase. The first and
 # last empty stretches offer a stronger lower bound than this increase.
 pre=c[0,site[pick]]-pi[site[pick]]
 post=c[site[drop],0]+pi[site[drop]]
 assert pre.min()+post.min()>=0
 table=[]
 for k in range(1,66):
  dist_lb=(base+11)//12+np.sort(pre)[:k].sum()+np.sort(post)[:k].sum()
  energy=(k+168)*235
  # Charging time has to cover distance less the charge left on final legs.
  timed=25*(dist_lb+dur.sum())+8*max(0,dist_lb-k*235)
  if timed<=2400*25*k and dist_lb<=energy:
   table.append((k,int(dist_lb),int((dist_lb+234)//235-k)))
 if verbose:print('active range',table[0],table[-1],'loaded',load@minlength,'balance',adjust,'base',base)
 return table

