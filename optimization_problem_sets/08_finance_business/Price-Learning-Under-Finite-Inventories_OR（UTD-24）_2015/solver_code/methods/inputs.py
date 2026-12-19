SHAPES = [(4,2,2), (4,1,3), (5,2,2), (6,2,3), (4,2,4), (5,3,3), (7,2,3),
          (10,8,2), (5,2,5), (7,5,3)]

IDS = [f"{group}_{j:02d}" for group, count in (("small",3),("medium",4),("large",3))
       for j in range(1,count+1)]

def generate(case):
    k = IDS.index(case)
    s,c,t = SHAPES[k]
    return {"id":case,"S":s,"C":c,"T":t,"link":"logit","price_bounds":[0.25,16],
            "beta_box":[[0.75,1.75],[-1.5,-0.875]],
            "evaluation_only_beta":[1.0+(k%6)/8,-1.375+(k%5)/16],
            "model":"adaptive prices with unknown beta; realized sales only",
            "index":"decision per positive-stock reachable sales prefix, including past seasons",
            "root_mass":1,"zero_stock":"skip to next reset; no sale and no feedback",
            "design":{"prices":[1,2],"prior_weights":[1,1],
                      "parameter_support_exp":[[[5,2],[1,4]],[[21,4],[2,5]]],
                      "scope":"equal-prior exact Bayesian optimization within two public selling prices; support encodes exp(beta0),exp(beta1) as rational pairs"}}
