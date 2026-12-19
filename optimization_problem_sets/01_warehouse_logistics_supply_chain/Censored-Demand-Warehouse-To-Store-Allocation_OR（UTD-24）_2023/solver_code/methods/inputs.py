import numpy as np

def generate(tier,index):
    n={"small":4,"medium":9,"large":15}[tier]
    rng=np.random.default_rng(5223+17*index+n)
    return {"stores":n,"periods":2,"warehouse_units":int(round(n*(5.35+.25*index))),
            "demand_labels":[1,4,5,6,7,8],"raw_support":[.75,8.5],
            "holding":rng.uniform(.65,1.2,n).tolist(),"shortage":rng.uniform(3.,5.5,n).tolist(),
            "shipping":rng.uniform(.25,.65,n).tolist(),"disposal":.12,
            "low_mass_by_type":[.24+.04*index,.61-.04*index],
            "high_weights":[[.08,.12,.20,.25,.35],[.31,.22,.21,.16,.10]],
            "prior_probability_type1":rng.uniform(.25,.75,n).tolist(),
            "first_delivery_menu":[[2+(j%3==0) for j in range(n)],[2+(j%3!=0) for j in range(n)]],
            "model":"Censored two-period finite approximation: choose an initial feasible allocation; then optimize all integer shipments after the joint observable stockout history. Independent unknown store types with public priors.",
            "continuous_reference":"Each label represents a cell with uniform conditional density; partition at midpoints of adjacent labels. Two fixed type profiles are evaluated separately."}
