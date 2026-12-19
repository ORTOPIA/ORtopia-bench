TIERS={"small":(10,[22,26,30],100),"medium":(72,[115,125,138,150],10000),
       "large":(640,[1350,1450,1550],1000000)}

def generate(tier,j):
    G,hs,target=TIERS[tier]
    return {"id":f"{tier}_{j+1:02}","grid_radius":G,"horizon":hs[j],"threshold":target,
            "route_metres":2560,"cruise_metres_per_step":64,"epoch_steps":24,"target_buses":1,
            "scheduled_reference_buses":1,"standby_count":1,"arrivals_per_metre_step":(4+j)/131072,
            "boarding_steps":1.,"alighting_steps":.5,"passenger_cost":1/16,"agency_cost":(3+j)/32,
            "large_shock_metres":80+16*j,"small_shock_metres":20+4*j,
            "initial_target_deviation_grid":max(1,G//4),"max_abs_deviation_metres":960,
            "shock_probabilities_eighths":[1,2,2,2,1],"epoch_cost_rounding":"nearest millionth; ties even"}
