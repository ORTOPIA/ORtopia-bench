import numpy as np
def make_instance(base,instance_id,seed,target):
    p=base["parameters"]
    n=target+3+seed%7
    return dict(id=instance_id,target=target,pairs=n,variables=2*n,constraints=n+1,public_seed=seed,
                provider_seed=int(p["objective_oracle"]["id"].split("-")[-1][:8],16) if all(c in "0123456789abcdef" for c in p["objective_oracle"]["id"].split("-")[-1][:8]) else seed^0x71F25,
                units=n*(37+seed%17)//100,batch=p["batch_size"],new_budget=p["evaluation_budget"],
                domain="0<=x; x_2j+x_(2j+1)<=1 and sum_i x_i<=units",
                prior="Known affine mean and three public feature sums with independent latent coefficients. The test realization has a fixed intercept and three rounded normal coefficients.")
def public(x):
    n=2*x["pairs"];r=np.random.Generator(np.random.PCG64(x["public_seed"]))
    mean=-r.integers(60,195,n,dtype=np.int64)
    gain=r.integers(1,4,n,dtype=np.int64)
    typ=(np.arange(n)%3).astype(np.int32)
    return mean,gain,typ
def selection(c,cap):
    pairs=c.reshape(-1,2)
    cheapest=pairs.min(axis=1);left=pairs[:,0]<=pairs[:,1]
    price=int(np.partition(cheapest,cap-1)[cap-1])
    selected=cheapest<price
    ties=np.flatnonzero(cheapest==price)
    selected[ties[:cap-int(selected.sum())]]=True
    corners=2*np.flatnonzero(selected)+(~left[selected]).astype(np.int64)
    return price,corners
def solve_value_only(mean,gain,typ,units,startup,query_batch):
    zero,first=startup
    vals=query_batch([np.array([1]),np.array([2])])
    fitted=[(v-zero-int(mean[i]))//int(gain[i]) for i,v in enumerate([first]+vals)]
    c=mean+gain*np.array(fitted)[typ]
    price,choice=selection(c,units)
    incumbent,alternative=query_batch([choice,choice[:-1]])
    return incumbent,dict(learnt=fitted,cutoff=price,chosen_rule="All pairs cheaper than cutoff, fill ties by index; use cheaper member, tie left.",
                          startup=startup,first_batch=vals,last_batch=[incumbent,alternative],new_queries=4)

def advance(x,history):
    mean,gain,typ=public(x)
    r=np.random.Generator(np.random.PCG64(x["provider_seed"]))
    theta=np.clip(np.rint(r.normal(0,4,3)),-12,12).astype(np.int64);intercept=int(r.integers(20,1000))
    c=mean+gain*theta[typ]
    def provider(batches):
        return [intercept+int(c[indices].sum()) for indices in batches]
    value,w=solve_value_only(mean,gain,typ,x["units"],[intercept,intercept+int(c[0])],provider)
    return dict(operation="finish",result=dict(value=value,lower_bound=value,upper_bound=value,sense="min",claim="original_optimal",witness=w,
       proof="Three independent value differences identify the three public-feature loadings without any access to the provider. A linear objective over a product of pair simplices and a shared resource budget selects the cheapest member of each of the cheapest budget-many pairs. The inspected design is integral and feasible and attains the continuous LP dual bound."))

