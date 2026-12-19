# On the Optimal Control of Parallel Processing Networks with Resource Collaboration and Multitasking

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0504** · General Optimization and Network Modeling

Scheduling parallel processing networks with resource collaboration and multitasking

## Business setting

In a parallel processing network, each arriving job joins the buffer for its type, receives service once, and leaves. A job may need several resources at the same time, and a resource may be needed by several job types. In a hospital, for example, an examination may require a clinician and a scanner together, while another activity needs only the clinician. Serving one buffer affects when the other can receive service. The scheduling decision allocates processing time to the buffers to minimize the expected discounted cost of jobs in the system, including jobs in service.

<!-- scenario-figure:start -->
![Scheduling parallel processing networks with resource collaboration and multitasking](assets/scene_en.png)

Scheduling parallel processing networks with resource collaboration and multitasking
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/3](assets/mathematical_model/page-01.svg)

![Mathematical model 2/3](assets/mathematical_model/page-02.svg)

![Mathematical model 3/3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

## Statements and reference solutions

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Full model description](problem_description/model_details.md)

Cost interval of the scheduling policy in the original queue.

[Browse the ten inputs, policies and evaluations](data_instances/README.en.md)

## Reproduction and checking

[Instance generator](generator.py) · [Solver](solver_code/solver.py) · [Checker](solver_code/check_feasibility.py) · [Submission template](solution_template.json)

Run from this problem directory. The checker recomputes the registered policy and its evaluation.

```shell
python generator.py --case small_01 --output regenerated
python solver_code/solver.py --instance-file data_instances/small/I001/instance.json --output reproduced/solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution reproduced/solution.json
```

## Lean verification

One resource at one observation time; service aggregates all simultaneously required uses of that resource in common integer time units.
[Source formula](mathematical_model.tex#L16) · [Row and witnesses](lean/Standard.lean)

Eliminate explicit resource idleness and queue population from the balance formulation, preserving service clocks, head-of-line conditions, heavy-resource nonidling and the same diffusion-scaled discounted holding cost.

Renewal counts, incidence sums and path predicates are supplied. Both sides use the same discounted expectation functional. No scheduling optimality or heavy-traffic limit follows from elimination.

[L6–31](mathematical_model.tex#L6-L31), [L33–43](mathematical_model.tex#L33-L43), [L56–67](mathematical_model.tex#L56-L67) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0504
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

Erhun Özkan (2021). On the Optimal Control of Parallel Processing Networks with Resource Collaboration and Multitasking. *Stochastic Systems*. [DOI](https://doi.org/10.1287/stsy.2021.0075) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


## Empirical instance

[Data provenance, calibrated inputs, solution and independent verification](empirical_data/empirical_01/README.md)
