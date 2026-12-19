import numpy as np

CASES={"small":([6,7,8],10,100),"medium":([74,80,86,94],48,10000),"large":([1180,1230,1280],240,1000000)}

RADII=[.125,.375,.75,1.]

TAUS=[2.,4.]

def generate(tier,k):
    zs,H,threshold=CASES[tier];z=zs[k]; rng=np.random.default_rng(18033+483*z+k)
    choices=rng.choice(390*4*6,size=z,replace=False)
    return {"id":f"{tier}_{k+1:02}","target":threshold,"epochs":H,"step":.5,
            "horizon":H*.5,"dimension":1,"norm":2,"constant_shared_tau_menu":TAUS,"radius_menu":RADII,
            "zones":[{"volume_eighths":10+int(i)//24,"initial_demand_count":3+(int(i)//6)%4,
                "excess_supply_count":1+int(i)%6} for i in choices],
            "arrival_count_rate":"initial_demand_count/4 for both types","density_grid":"counts 1 through 24; linear interpolation"}
