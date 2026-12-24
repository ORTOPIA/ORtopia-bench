from survey190 import *
@njit
def timing(X,H,h,move,gaps):
 M=np.zeros((2,289),np.int64)
 for i in range(len(h)):
  app=i%4
  if app>=2:continue
  gone=0;red=0;end=0
  mask=0
  for k in range(15,-1,-1):
   if H[i,k]==1 and move[i,k]and not ((gone>>gaps[i,k])&1):
    gone|=1<<gaps[i,k];mask|=1<<k
  for k in range(16):
   if H[i,k]==0 or ((mask>>k)&1):continue
   red+=1;end=max(end,X[i,k])+h[i]
  for s in range(80,289):
   M[app,s]=max(M[app,s],end-h[i],s+(red-1)*h[i],s+80)
 return M
