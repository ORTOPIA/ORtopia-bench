def lost_spec(tier, i):
    h = {"small":11,"medium":90,"large":840}[tier]+i*3
    return dict(horizon=h, order_cap=3+i%2, lead_time=1, demand=[0,1,2],
                masses=[0.19+i*.035,0.37-i*.025,0.44-i*.01],
                holding=1.+i*.23,lost=3.6+i*.37,
                model="20: finite-horizon integer orders for the full-policy problem; source PIL and infinite average bounded separately")
