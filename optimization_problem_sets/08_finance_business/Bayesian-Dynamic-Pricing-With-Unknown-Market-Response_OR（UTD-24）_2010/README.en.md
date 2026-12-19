# Dynamic Pricing with a Prior on Market Response

**English** · [简体中文](README.md#chinese)

**P0491** · Finance and Business

Bayesian dynamic pricing of finite inventory with a hidden Poisson arrival rate

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The seller uses remaining stock, sales times and elapsed time to infer the arrival rate and adjust prices. Visits without a sale and customers’ willingness to pay stay hidden.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/3](assets/mathematical_model/page-01.svg)

![Mathematical model 2/3](assets/mathematical_model/page-02.svg)

![Mathematical model 3/3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

Pricing a limited stock of winter apparel when customer traffic is unknown

A store has received its entire stock of one winter item. The units are identical, cannot be divided, and will not be replenished. The manager wants to choose what price to display now and how to change it as the item sells. There is no fixed clearance date in the model. A payment received later is worth less under a given positive continuous discount rate.

The store knows how customers' willingness to pay is distributed. The distribution has a differentiable density on the positive half-line and a nondecreasing hazard rate. What the store does not know is how quickly potential customers arrive. There is one underlying arrival rate for the item. The store starts with a finite list of possible Gamma distributions for that rate and a probability for each entry. Conditional on the hidden rate, arrivals follow a Poisson process. Each customer independently has a reservation price. If a unit is available and the displayed price is affordable, the customer buys one. Otherwise the customer leaves permanently. The manager sees the time of a purchase but receives no record of someone who walked away.

A quiet afternoon therefore carries different information at different prices. At a price almost everyone would accept, a long wait is evidence of low traffic. At a high price, many arrivals could have gone unseen. The manager keeps track of units remaining and updates the distribution of the arrival rate using both the purchases and the prices in force while waiting. A purchase removes one unit and increases every Gamma shape by one. Between purchases every Gamma rate parameter increases by the time integral of the probability that a customer would have accepted the displayed price. A purchase also weights each component in proportion to its pre-sale mean arrival rate.

Choose a measurable pricing rule using the current inventory and posterior distribution parameters. It can set any finite real price while stock remains and must display an infinite price at stockout. Maximize the expected sum of discounts times payments up to and including the final sale, averaging over the unknown rate, arrivals and reservation prices. Charging zero wherever the rule would charge a negative price preserves who buys and weakly improves revenue.

The ten frozen cases use exponential reservation prices. All positive-weight components of a case describe the same uncertain Gamma rate, so their probabilities stay fixed while the rate estimate changes. These cases admit certified bounds on the best expected revenue and on the loss of the returned rule. For genuinely different active components, the paper gives conflicting updates for the probabilities during a wait, and the certificates do not extend to that setting.

<!-- benchmark:scenario-summary:end -->

The three large cases have a controllable quote at 1,000,000, 1,000,101, and 1,000,202 stock levels. The Bellman recurrence provides candidate quotes. A discounted occupation LP then chooses between two feasible quotes at every positive stock level of the same store. The first native LP has 2,000,000 columns and 1,000,000 rows. The feasible revenue lower bound and the unrestricted posterior-feedback upper bound use the original prior.

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `actions`, `certificates`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The model optimizes expected discounted revenue over admissible feedbacks. Results enclose the global value and quantify the returned policy’s gap.

Runtime requirements include Python 3.10+ (standard library)

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Vivek F. Farias, Benjamin Van Roy (2010). Dynamic Pricing with a Prior on Market Response. *Operations Research*. [DOI](https://doi.org/10.1287/opre.1090.0729) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->


## Empirical instance

[Data provenance, calibrated inputs, solution and independent verification](empirical_data/empirical_01/README.md)
