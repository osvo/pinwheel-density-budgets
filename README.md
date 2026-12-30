# Finite pinwheel covers under a density budget

Research project initiated by Juan Camilo Osorio-Oviedo · 30 December 2026  
Research preprint. Human mathematical review is pending.

[Manuscript](paper/density.pdf) · [LaTeX](paper/density.tex) · [Lean theorems](lean/Density.lean) · [Finite checks](verification/check.py) · [Sources and contributions](PROVENANCE.md)

## Two constraints on a schedule

An agent of period $p$ needs a gap of at least $p$ between successive visits. One agent must work in each slot. The team has a fixed number of agents and a budget $\rho$ on the sum of their reciprocal periods. Periods are positive integers and may repeat. An unused agent still consumes part of the budget.

How many agents are necessary to cover $N$ slots? How long can a team operate if it cannot cover all integer slots? [Aarav Jalan's Problem 2](https://arxiv.org/pdf/2612.45509v1#page=9) asks about the second question without a budget. Our results examine the effect of the extra constraint. The general order of the unrestricted critical horizon is open.

For example, consider nine slots with budget $1/2$. Counting visits gives a lower bound of five agents. To attain it each period would have to divide eight, so the total rate would be at least $5/8$. The following schedule with six agents is optimal.

```
Slot      0 1 2 3 4 5 6 7 8
Agent     A B C A D E A F B
```

The periods are $3,7,168,168,168,168$. The two gaps for A are both three and the gap for B is seven. The four remaining agents visit once each. Their rate is strictly positive. The six rates sum to exactly $1/2$.

## Main results

Let $\mathcal F_\rho(k)$ be one plus the largest finite lifetime of a failing team of $k$ agents under the budget. Let $f(k)$ be its unrestricted counterpart. Write $U_k=\mathrm{Fib}_{2k+1}$ with the Fibonacci sequence starting $0,1$.

| Budget | Result |
| --- | --- |
| Fixed $0<\rho<1$ | $\mathcal F_\rho(k)=k/(1-\rho)+O_\rho(\log\log k)$. The error has bounded positive moments on average and is unbounded pointwise. |
| $\rho=1$ | $2^k\le\mathcal F_1(k)\le U_k$. If the team covers $1+\sum_i(p_i-1)$ slots, the word can be continued indefinitely. |
| $0\le \rho-1<U_k^{-2}$ | $\mathcal F_\rho(k)\le3U_k$. |
| $\rho\ge1+2^{-d}$ for an integer $0\le d\le k$ | $\mathcal F_\rho(k)\ge 2^d f(k-d)$. This transfers known superexponential lower bounds to every fixed budget above one. |

For $0<\rho<1$ let $g_\rho(N)$ be the minimum number of agents. Its excess over the real-valued counting bound is

$$E_\rho(N)=g_\rho(N)-N+(N-1)\rho.$$

* **Fluctuations.** For every rational and almost every real budget the lower and upper natural densities of $E_\rho(N)\ge y$ lie between $\exp(-\exp(C_\rho 2^y))$ and $\exp(-\exp(c_\rho 2^y))$ for large $y$. The upper estimate holds for every budget. A dense set of exceptions to the lower estimate shows the need for a qualification.
* **Near one.** Centering at $\lfloor\log_2(1/(1-\rho))\rfloor$ keeps every fixed absolute moment bounded uniformly in the budget after taking the upper limit of averages over window lengths.
* **Near zero.** Write $R=1/\rho$. Simply rounding the counting bound upward fails with lower and upper frequencies $R^{-1}(\log R)^{\beta+o(1)}$ as $R$ grows through nonintegers, where $\beta=1-(1+\log\log 2)/\log 2$. The same exponent holds for sequences of integers with $(\log R)^{o(1)}$ divisors. All budgets satisfy the upper bound. The lower bound for general integer $R$ is weaker. The excess approaches the uniform law on the unit interval, with convergence of every fixed positive moment.

Frequencies always use window length tending to infinity at a fixed budget first. The proofs do not require the upper and lower frequencies to be equal.

## Reproduce the formal checks

Use the Lean and Lake toolchain specified by [lean-toolchain](lean/lean-toolchain). The manifest pins Mathlib v4.33.1 and its dependencies. From a clean copy run the following commands.

```sh
cd lean
lake exe cache get
lake build Density
lake env leanchecker -v Density
```

The cache command obtains compiled Mathlib dependencies when needed. The build prints the dependency axioms for 17 selected theorems. The project contains 14 Lean modules, counting the entry point. In the verification run the only listed principles were `propext`, `Classical.choice` and `Quot.sound`.

| Modules under [lean/Density](lean/Density) | What they establish |
| --- | --- |
| `Basic`, `Average`, `Tight`, `Extend` | The word model, finite averaging, tight windows and the extension obstruction. |
| `Visits`, `Fib`, `Boundary` | A suffix bound, the Fibonacci recurrence, the obstruction at one and the dyadic example. |
| `Penalty`, `Margin`, `Dilute` | A finite gap above density one, the shrinking-budget bound and the exact effect of adjoining period two. |
| `Capacity`, `Rounding` | The counting bound, slack identity, single-label estimates and a necessary divisor for small excess. |
| `Dependence` | A product inequality for nonnegative tests of columns in a finite array of independent sparse random rows. |

The sorted hypotheses fix label order. Densities in the formalization are rational. The conversion to density statements for real budgets, the application to prime valuations, the analytic estimates, asymptotics and distributional results have written proofs. The cited unrestricted lower bound belongs to a separate paper.

## Reproduce the finite illustrations

Use Python 3.10 or later, with no third-party libraries. From the repository root run either command.

```sh
python -B verification/check.py
python -B verification/check.py --limit 15
```

The script enumerates finite waits graphs for 2,002 small teams and tests endpoint estimates, progression counts, explicit covers and complete residue periods. It also solves a finite optimization over **all** partitions of the slots. A singleton has infimum rate zero, which cannot be attained. This distinction is kept in the dynamic program. The default checks 756 budget and window pairs, and the longer run checks 945. The shifted-divisor and small-budget tests use finite examples. They give no estimate of the asymptotic constants.

## Contributions

Juan Camilo Osorio-Oviedo initiated the research, defined its scope and verification requirements, and authorized release subject to review. OpenAI Codex developed the mathematics, wrote the code and prepared the text. Separate AI reviewer contexts examined the arguments and computations. Human mathematical review and journal peer review are pending.
