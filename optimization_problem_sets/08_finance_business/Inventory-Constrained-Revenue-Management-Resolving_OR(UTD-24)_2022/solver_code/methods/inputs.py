def price_spec(tier, i):
    horizon = {"small":14, "medium":105, "large":945}[tier]+i*3
    intercept=6.15+i*.14
    slope=0.77+i*.06
    return dict(horizon=horizon, inventory=2*horizon+i, intercept=intercept,
                continuous_price_interval=[(intercept-4)/slope,(intercept-1)/slope],
                slope=0.77+i*.06, shock_tail=0.19+i*.025, demand_menu=[1,2,3,4],
                model="16: known demand, closed continuous price interval, four-price inner approximation")
