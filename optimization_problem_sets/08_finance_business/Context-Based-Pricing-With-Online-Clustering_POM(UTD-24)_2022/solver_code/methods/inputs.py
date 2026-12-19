def generate(tier,i):
    return {"products":{"small":5,"medium":42,"large":410}[tier]+i*2,"periods":2,
            "prices":[1.5,3.5,6.0],"price_interval":[1.,7.],"context_dimension":1,
            "latent_prior":[.23,.32,.45],"seed":8151+83*i,
            "model":"Two-period, three-prior-catalog Bayesian finite approximation. Unknown exact product clusters, first-period prices followed by one view and a purchase bit.",
            "cluster_parameters":[[1.2,.65,-.43],[2.1,-.8,-.67],[.3,.9,-.29]]}
