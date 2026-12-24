from survey190 import *
def valmin(i,t):
 l,r=L[i]
 return max(l,t-288),min(t-r,288)+1
def evaluate(earlyX,knots,laterX):
 best=np.zeros((577,2),np.int64);at=best.copy()
 for j in range(2):
  for c in range(B,577):
   v,w=valmin(j+2,c)
   arr=laterX[j,v:w,c];best[c,j]=min(arr);at[c,j]=v+np.argmin(arr)
 candidates=[]
 for t in range(A,501):
  values=np.zeros((2,len(knots)),np.int64)
  for j in range(2):
   v,w=valmin(j,t)
   values[j]=earlyX[j,:,v:w,t].min(1)
  for c in range(B,577):
   lower=best[c].sum()+t*2*16*16384-np.int64(X.sum())if False else best[c].sum()+t*2*16*16384-Xsum
   hit=np.searchsorted(knots,t+c)
   if hit==0:hit=1
   u=knots[hit-1];v=knots[hit]
   first=(values[:,hit-1]*(v-t-c)+values[:,hit]*(t+c-u))
   lb=lower+((first+v-u-1)//(v-u)).sum()
   if lb/budget<1630:candidates.append((int(lb),t,c))
 return sorted(candidates),at
Xsum=int(X.sum())
if __name__=='__main__':
 C=np.load('early190.npz');D=np.load('later190.npy')
 result,at=evaluate(C['A'],C['knots'],D)
 print(len(result),[(round(t/budget,6),i,j,at[j].tolist())for t,i,j in result[:14]])
