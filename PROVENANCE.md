# Sources, scope and contributions

This document records what is taken from earlier work, the new claims in this research preprint, and the limits of verification.

## Relation to pinwheel covering

- [Aarav Jalan, *Finite Horizons in Pinwheel Covering*, arXiv:2612.45509v1, 24 December 2026](https://arxiv.org/abs/2612.45509v1). Section 8, Problem 2 asks how the unrestricted critical horizon grows. We use the definition of failure, the compactness equivalence of Lemma 2.3, finiteness from Theorem 3.5, and the period-two case of the compression in Theorem 3.1. The upper constraint on the sum of reciprocal periods is an additional parameter in this paper.
- [S. Kanellopoulos, *Finite Pinwheel Covering*, ISAAC 2026](https://doi.org/10.4230/LIPIcs.ISAAC.2026.45). That finite model prescribes how often each agent must be used. Here the numbers of visits are free.
- [Blake Stone research repository, *Pinwheel covering is PSPACE-complete*, 29 December 2026](https://github.com/blakestone-x/math/tree/ab13f1c04f0033bc82d703d216c187626ac49ba6/Graph-Algorithms/Fotakis-Et-Al-Pinwheel-Covering-PSPACE-Complete-20261229). Perpetual periodic schedules are tight at density one by frequency counting. Section 2 gives a test for a single finite word and a quantitative gap above one.
- [Blake Stone, *Pinwheel covering: A tripling family and critical horizons beyond the dyadic scale*, 30 December 2026](https://github.com/blakestone-x/math/tree/3060808b7615d98d0bdb820f87117d25a4d5641e/Combinatorics/Jalan-PinwheelCovering-ExactTriplingCriticalHorizons-20261230). The unbounded ratio to the dyadic scale was already known.
- [Research note in blakestone-x/math, *Superexponential lower and double-exponential upper bounds for pinwheel covering critical horizons*, 30 December 2026](https://github.com/blakestone-x/math/tree/ec5b920aef0a6ce4138ed5e9f51b2e38ed4f6081/Combinatorics/Jalan-PinwheelCovering-SuperexponentialCriticalHorizon-PotentialTensorProduct-20261230). Its lower bound already implies superexponential growth at every fixed budget above one after dilution. We adapt its sorted-suffix argument in proving upper bounds at one.
- [Companion preprint, *Long finite pinwheel covers from capped repetitions*, commit d34d3e34a0ba](https://github.com/osvo/pinwheel-critical-horizons/tree/d34d3e34a0ba6b936088650402b417cd00b4d7a2). The coefficient of the lower bound for the logarithm above one uses that result. The proofs at and below one are independent of its construction and enumeration.

Two further related preprints concern [packing](https://github.com/osvo/pinwheel-packing-horizons/tree/c43a00eaef96b31cb2f833bb17d2fe16083bb916) and [large densities of failing teams](https://github.com/osvo/pinwheel-covering-extrema/tree/6987de23bf4289c792fb9c27a4b9c24a7adc12f2). They are separate from the present optimization.

## Arithmetic inputs

- [Curtiss](https://doi.org/10.2307/2299023), [Takenouchi](https://doi.org/10.11429/ppmsj1919.3.6_78), [Nathanson](https://doi.org/10.1016/j.jnt.2022.07.005) and [Kovač and Tang, v3](https://arxiv.org/abs/2607.28387v3) are background on approximation by unit fractions. Section 4 proves the residual bound used here, allowing repetitions. It does not require a characterization of best approximants.
- [Kevin Ford, *The distribution of integers with a divisor in a given interval*, Annals of Mathematics (2008)](https://doi.org/10.4007/annals.2008.168.367), Corollary 2, gives the ordinary dyadic divisor estimate. [Ford, *Rough integers with a divisor in a given interval*, J. Aust. Math. Soc. (2021)](https://doi.org/10.1017/S1446788719000442), Theorem 1(ii) and Remark 1, give the rough-number estimate. We pass to multiples of rough divisors, use disjoint progressions with adjustable periods and control simultaneous failures at nearby shifts. The number-theoretic exponent is Ford's. The application to the frequency of attaining a schedule's integer capacity bound is the result here.

## What remains open

The unrestricted growth problem, the exact critical horizon at unit density and part of the range of shrinking margins above one remain open in this paper. Upper and lower natural densities need not coincide by any argument given here. For general reciprocal integer budgets the matching small-budget logarithmic exponent is not claimed.

## Contributions and materials

Juan Camilo Osorio-Oviedo initiated this project, set the research scope and verification requirements, and authorized public release subject to review. OpenAI Codex developed the mathematical arguments, searched the literature, implemented the formalization and finite tests, and prepared the manuscript. Separate AI reviewers checked the mathematical arguments, source comparisons and numerical reproductions. Human mathematical review and journal peer review remain pending. The project credit does not represent human approval of the proofs or assumption of journal authorship.

The distributed text, verification script and Lean sources were prepared in this project. No third-party manuscript, source checkout, dependency cache or compiled executable is included. The toolchain and package manifest identify external dependencies, which retain their own terms. The results are stated with reference to the sources available at preparation. Absence of a matching item in a literature search cannot establish priority.
