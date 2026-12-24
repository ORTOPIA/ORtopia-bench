from frozen import *
from scipy.optimize import linprog
d,a,rec=data('P0006')
B=a['budget'];p=np.load('P0006_prices.npz')['p']
V=np.load('tmp6.npy')
idx=np.arange(len(V))
def top(p,g=1e-5):
    C=V[:,:,3]-V[:,:,:3]@p
    opt=C.argmax(1);best=C[idx,opt]
    w=V[idx,opt,:3]
    subgrad=B-w.sum(0)
    I,J=np.nonzero((C>=best[:,None]-g)&(np.arange(C.shape[1])!=opt[:,None]))
    print('ub',B@p+best.sum(),'res',subgrad,'l',len(I),'m',len(set(I)))
    print([(i,j,j//96,opt[i]//96,round(best[i]-C[i,j],9))for i,j in zip(I[:20],J[:20])])
    return I,J,w,opt
if __name__=='__main__':top(p,0.00011)
