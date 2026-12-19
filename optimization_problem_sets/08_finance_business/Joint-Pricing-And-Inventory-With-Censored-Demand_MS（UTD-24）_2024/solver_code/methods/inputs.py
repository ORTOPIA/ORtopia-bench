def generate(tier,i):
    return {"periods":{"small":9,"medium":30,"large":115}[tier]+i*2,"stock_cap":6,
            "prices":[2,4,6],"continuous_price_interval":[1,7],"prior_type1":.35+.05*i,
            "high_probabilities":[0.4,0.5],"holding":.58+.05*i,"lost":1.7+.09*i,
            "belief_identifiability":"Likelihood ratios for high and low are 5/4 and 5/6. Unique prime factorization (3 and 5) makes the pair of informative counts uniquely recoverable from the odds.",
            "demand":"For price p, demand is 4-p/2 plus a nonnegative shock. The two discrete endpoints are 0 and 3. Its probability of being high depends on a fixed unobserved law.",
            "continuous_law":"In each fixed world, z has density (1+g*(2z/3-1))/3 on [0,3], g=6*(Pr(high)-0.5). In the original notation the mean curve is d(p)=4-p/2+3*Pr(high), and the centered noise is epsilon=z-3*Pr(high). The two-point quadrature preserves the mean."}
