import Density.Extend
import Density.Visits
import Density.Fib

/-!
Exponential bounds at density one.
The upper bound uses only the finite failure predicate. The lower
example has density strictly below one for every finite k.
-/
namespace Density
open Finset

theorem mass_mono (p : Periods) {j k : ℕ} (h : j ≤ k) : mass p j ≤ mass p k := by
  unfold mass
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => by positivity)

theorem boundary_upper (p : Periods) (k : ℕ) (hp : valid p k) (hs : sorted p k)
    (hd : mass p k ≤ 1) (hf : Fails p k) : ¬ Covers p k (Nat.fib (2*k+1)) := by
  change ¬ Covers p k (bound k)
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hc
    have hu (j : ℕ) (hj : j < k) : p j ≤ (k-j)*bound j := by
      have hfail := ih j hj (fun i hi => hp i (hi.trans hj))
        (fun u v huv hv => hs u v huv (hv.trans hj))
        ((mass_mono p hj.le).trans hd) (hf.prefix hj.le)
      obtain ⟨w,hw⟩ := hc
      exact suffix_period hw hs hfail (bound_far k j hj.le)
    have hW : spanW p k + 1 ≤ bound k := by
      unfold spanW
      conv_rhs => rw [bound_formula]
      rw [width_range, Nat.add_comm]
      apply Nat.add_le_add_left
      exact sum_le_sum fun j hj => (Nat.sub_le (p j) 1).trans (hu j (mem_range.mp hj))
    exact failure_by_width hp hd hf (hc.shrink hW)

def dyadic (i : ℕ) := 2^(i+1)

theorem dyadic_valid (k : ℕ) : valid dyadic k := by
  intro i _
  unfold dyadic
  positivity

theorem dyadic_sorted (k : ℕ) : sorted dyadic k := by
  intro i j hij _
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i+1 ≤ j+1)

theorem dyadic_mass (k : ℕ) : mass dyadic k = 1 - 1 / (2:ℚ)^k := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    unfold mass at *
    rw [sum_range_succ, ih]
    rw [dyadic, Nat.cast_pow, Nat.cast_ofNat]
    simp only [pow_succ]
    field_simp
    ring

theorem dyadic_fails (k : ℕ) : Fails dyadic k := by
  refine ⟨spanW dyadic k + 1, fun hc => ?_⟩
  have h := density_necessary (dyadic_valid k) hc (by omega)
  rw [dyadic_mass] at h
  have ha : 0 < 1 / (2:ℚ)^k := by positivity
  linarith

theorem dyadic_lift {k n : ℕ} (hc : Covers dyadic k n) :
    Covers dyadic (k+1) (2*n+1) := by
  obtain ⟨w,hw⟩ := hc
  refine ⟨fun t => if t%2=0 then 0 else w (t/2)+1,?_,?_⟩
  · intro t ht
    dsimp only
    split
    · omega
    exact Nat.succ_lt_succ (hw.1 _ (by omega))
  intro i j hij hj he
  dsimp only at he ⊢
  by_cases hi : i%2=0
  · rw [if_pos hi] at he ⊢
    by_cases h : j%2=0
    · change i+2 ≤ j
      omega
    simp [h] at he
  rw [if_neg hi] at he ⊢
  by_cases h : j%2=0
  · simp [h] at he
  rw [if_neg h] at he
  have hg := hw.2 (i/2) (j/2) (by omega) (by omega) (by omega)
  have hpow : dyadic (w (i/2)+1) = dyadic (w (i/2))*2 := by unfold dyadic; rw [pow_succ]
  rw [hpow]
  omega

theorem dyadic_covers (k : ℕ) : Covers dyadic k (2^k-1) := by
  induction k with
  | zero => exact ⟨fun _ => 0,fun i hi => by simp at hi,fun _ j _ hj => by simp at hj⟩
  | succ k ih =>
    have h : 0 < 2^k := by positivity
    rw [pow_succ, show 2^k*2 - 1 = 2*(2^k-1)+1 by omega]
    exact dyadic_lift ih

theorem boundary_lower (k : ℕ) :
    ∃ p, valid p k ∧ sorted p k ∧ mass p k < 1 ∧ Fails p k ∧ Covers p k (2^k-1) := by
  refine ⟨dyadic,dyadic_valid k,dyadic_sorted k,?_,dyadic_fails k,dyadic_covers k⟩
  rw [dyadic_mass]
  exact sub_lt_self _ (by positivity)

end Density

