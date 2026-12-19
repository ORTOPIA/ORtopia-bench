CASES={"small":(4,[27,31,35]),"medium":(32,[90,105,118,132]),"large":(128,[1180,1270,1350])}

def generate(tier,j):
    m,hs=CASES[tier]
    return {"id":f"{tier}_{j+1:02}","threshold":{"small":100,"medium":10000,"large":1000000}[tier],
            "ticks_per_minute":m,"horizon_slots":hs[j],"arrival_rate_eighths":6+j,
            "utility_linear_coefficient_eighths":33+j,"waiting_cost_quarter_units":1,
            "service_cap_minutes":3,"menu_duration_ticks":[0,m,m+1,2*m,2*m+1],
            "empty_initial_workload":True}
