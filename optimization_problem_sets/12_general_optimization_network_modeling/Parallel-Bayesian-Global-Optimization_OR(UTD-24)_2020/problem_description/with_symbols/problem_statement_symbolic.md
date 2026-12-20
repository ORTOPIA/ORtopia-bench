# Global Minimization of a Black-Box Function with a Limited Evaluation Budget

## Design decision and evaluation budget

A design team chooses continuous settings for a system whose performance is expensive to measure. An evaluation may require a detailed simulation, a laboratory experiment, or a prototype test. The team’s decision is a vector $\bm{x}$ with $d$ real coordinates, where $d$ is a positive integer. The application supplies the exact feasible domain $\mathbb{A}\subseteq\mathbb{R}^{d}$. The model assumes that the function defining the domain is easy to evaluate and that, from any point in $\mathbb{R}^{d}$, a nearest feasible point can be computed quickly.

The objective is to minimize the true value $f(\bm{x})$ over all $\bm{x}\in\mathbb{A}$, where $f\colon\mathbb{A}\to\mathbb{R}$. A query at a feasible design returns a single, noise-free scalar. Repeating the same query returns the same value. The team has value-only access and receives no analytic expression, gradient, or Hessian through the interface. With a finite evaluation allowance, the team seeks a feasible design that approximately minimizes the realized objective.

Before choosing a synchronous batch, the team knows the prior model, the completed design and value records, and the remaining allowance. It chooses the entire ordered batch $\bm{X}=(\bm{x}_1,\ldots,\bm{x}_q)$ before seeing any of its responses, with $\bm{x}_i\in\mathbb{A}$ for every $i=1,\ldots,q$. The batch size $q$ is a positive integer, and $q=1$ gives sequential evaluation. A full batch requires at least $q$ remaining calls and consumes $q$ calls. Once all responses arrive, the team has the realized vector $f(\bm{X})=(f(\bm{x}_1),\ldots,f(\bm{x}_q))$ and can use the completed evaluations in its next decision.

## Completed evaluations

The ordered tuples $\bm{x}^{(1:n)}=(\bm{x}^{(1)},\ldots,\bm{x}^{(n)})$ and $\bm{y}^{(1:n)}=(y^{(1)},\ldots,y^{(n)})$ contain one design and its actual response for each completed record. The recorded designs are feasible and pairwise distinct, and $y^{(i)}=f(\bm{x}^{(i)})$ for every $i=1,\ldots,n$. The count $n$ is the common length of the two tuples. Both are empty when $n=0$.

## Gaussian-process prior for the objective

The team represents its uncertainty by the prior $f\sim\mathcal{GP}(\mu,k)$. In this model, nature draws $f$ once before any evaluations, and that realization supplies every response throughout the run. The mean function is $\mu\colon\mathbb{A}\to\mathbb{R}$ and the covariance kernel is $k\colon\mathbb{A}\times\mathbb{A}\to\mathbb{R}$. The kernel is symmetric and produces a positive semidefinite Gram matrix for every finite collection of feasible designs.

At a given batch $\bm{X}$, the joint prior for $f(\bm{X})$ is $\mathcal{N}(\bm{\mu}^{(0)},\bm{\Sigma}^{(0)})$. Its mean entry at position $i$ is $\bm{\mu}^{(0)}_i=\mu(\bm{x}_i)$, and its covariance entry at row $i$ and column $j$ is $\bm{\Sigma}^{(0)}_{ij}=k(\bm{x}_i,\bm{x}_j)$ for all $i,j=1,\ldots,q$.
