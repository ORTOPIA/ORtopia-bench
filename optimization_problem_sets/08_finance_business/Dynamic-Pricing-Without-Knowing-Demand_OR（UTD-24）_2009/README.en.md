# Dynamic Pricing Without Knowing the Demand Function

[简体中文](README.md) · [English](README.en.md)

**P0522** · Finance and Business · Dynamic pricing under nonparametric demand

## Business setting

A seller has a fixed amount of inventory and a deadline to sell it. A price increase raises revenue per unit but may slow purchases. The seller knows a class of possible demand functions and can learn about the actual market from sales. Each quotation therefore affects revenue, inventory and the evidence available for the next decision. The paper measures the worst fraction of revenue lost relative to a benchmark that knows demand from the outset.

<!-- benchmark:compiled-math:start -->
## Mathematical model

In continuous time the price can change with the observed history. Purchases occur at a Poisson rate determined by the current price and one unknown demand curve. Equation (5) defines the full-information deterministic revenue benchmark. Equation (8) minimizes worst-case relative regret over admissible policies. A feasible policy and a certified minimax interval are available for each original market. [Model in LaTeX](mathematical_model.tex)

The accent notation in Assumption 1 was verified against page 11 of the author manuscript. The direct-demand Lipschitz bound uses the upper-bar K and the inverse-demand bound uses the reciprocal of the lower-bar K.

![Mathematical model 1/2](assets/mathematical_model/page-01.svg)

![Mathematical model 2/2](assets/mathematical_model/page-02.svg)
<!-- benchmark:compiled-math:end -->

## Problem statements and reference solutions

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Model and scenario details](problem_description/model_details.md)

The ten finite instances have discrete observation epochs, two admissible demand curves and three price actions. The market selects one curve before the first quote. Sales inform subsequent decisions. Three small optima have exact rational certificates. Four medium and three large cases reached Gurobi optimality tolerances. The three large extensive forms each exceed one million structural constraints and were solved after optimality-preserving pruning. The original continuous-time minimax intervals remain open. [Model definition, results and original-model bounds](data_instances/README.en.md)

## Reproduction and validation

[Generator](generator.py) · [Finite solver](solver_code/solver.py) · [Original-model bounds](solver_code/solve_original.py) · [Policy checker](solver_code/check_feasibility.py) · [Submission template](solution_template.json)

Run these commands from the problem directory. Solving requires a Gurobi license for the chosen instance size. The default generator reproduces registered input bytes. The checker validates the submitted quotations and inventory transitions, replays both markets using rational arithmetic and checks the full-class certificate.

```shell
python -m pip install -r solver_code/requirements.txt
python generator.py --case small_01 --output regenerated
python solver_code/solver.py --instance-file regenerated/instance.json --output reproduced/solution.json
python solver_code/check_feasibility.py --instance-file regenerated/instance.json --solution reproduced/solution.json
python solver_code/solve_original.py --instance-file data_instances/small/I001/original_instance.json --output reproduced/original_reference.json
```

## Paper

Omar Besbes and Assaf Zeevi (2009). Dynamic Pricing Without Knowing the Demand Function: Risk Bounds and Near-Optimal Algorithms. *Operations Research* 57(6), 1407–1420. [DOI](https://doi.org/10.1287/opre.1080.0640)

[Author manuscript](paper.pdf)

<!-- scenario-figure:start -->
## Scenario

![During a finite selling season, the seller uses observed sales and remaining inventory to set the next price and minimize worst-case relative revenue regret.](assets/scene_en.png)

During a finite selling season, the seller uses observed sales and remaining inventory to set the next price and minimize worst-case relative revenue regret.
<!-- scenario-figure:end -->

