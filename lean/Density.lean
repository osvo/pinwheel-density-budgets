import Density.Rounding
import Density.Dependence
import Density.Dilute
import Density.Margin

/-!
# Finite pinwheel covers under a density budget

All formal statements use finite words on the first k labels and positive
integer minimum gaps. The counting results use a nonempty word of length
m + 1, with last index m. Density comparisons in Lean use rational numbers.

Theorems with paper proofs only include the asymptotic and metric results.
-/

#print axioms Density.counting_bound
#print axioms Density.excess_identity
#print axioms Density.first_slack
#print axioms Density.multiple_slack
#print axioms Density.remainder_le_slack
#print axioms Density.divisor_required
#print axioms Density.Shifts.product_bound
#print axioms Density.density_necessary
#print axioms Density.all_tight
#print axioms Density.extend_cover
#print axioms Density.failure_by_width
#print axioms Density.suffix_period
#print axioms Density.boundary_upper
#print axioms Density.boundary_lower
#print axioms Density.density_gap
#print axioms Density.margin_upper
#print axioms Density.dilute_many

