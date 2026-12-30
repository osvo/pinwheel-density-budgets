import Density.Penalty

/-!
If the density excess is smaller than the inverse square of the Fibonacci
bound, the first failure is at most three times that bound.
-/
namespace Density
open Finset
noncomputable section

theorem mass_step (p : Periods) (j : ℕ) :
    mass p (j+1) = mass p j + 1 / (p j : ℚ) := by
  unfold mass
  rw [sum_range_succ]

theorem margin_upper (p : Periods) (k : ℕ) (hp : valid p k) (hs : sorted p k)
    (hd : mass p k - 1 < 1 / (bound k : ℚ)^2)
    (hf : Fails p k) : ¬ Covers p k (3*bound k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rintro ⟨w,hw⟩
    have hb := bound_pos k
    have hleft (j : ℕ) (hj : j < k) : mass p j < 1 := by
      have hbj := bound_pos j
      have hr := bound_far k j hj.le
      rw [Nat.add_mul, one_mul] at hr
      have hbjk : bound j ≤ bound k := by omega
      have hq : (0:ℚ) < bound j := Nat.cast_pos.mpr hbj
      have hqk : (bound j : ℚ) ≤ bound k := Nat.cast_le.mpr hbjk
      have hdj : mass p j - 1 < 1 / (bound j : ℚ)^2 :=
        lt_of_le_of_lt (by linarith [mass_mono p hj.le] : mass p j - 1 ≤ mass p k - 1)
          (hd.trans_le (one_div_le_one_div_of_le (by positivity)
             (pow_le_pow_left₀ hq.le hqk 2)))
      have hfail := ih j hj (fun i hi => hp i (hi.trans hj))
        (fun u v huv hv => hs u v huv (hv.trans hj))
        hdj (hf.prefix hj.le)
      have hc : (k-j+1)*(3*bound j) ≤ 3*bound k := by
        rw [mul_left_comm]
        exact Nat.mul_le_mul_left 3 (bound_far k j hj.le)
      have hper := suffix_period hw hs hfail hc
      rw [mul_left_comm] at hper
      have hcap : p j ≤ (bound k)^2 := by
        have hsmall : 3 * (bound k) ≤ (bound k)^2+3 := by nlinarith [sq_nonneg (2*(bound k:ℤ)-3)]
        omega
      have hpq : (0:ℚ) < p j := Nat.cast_pos.mpr (hp j hj)
      have hlt : mass p k - 1 < 1 / (p j : ℚ) :=
        hd.trans_le (one_div_le_one_div_of_le hpq (by exact_mod_cast hcap))
      have hm := mass_mono p (show j+1 ≤ k by omega)
      rw [mass_step] at hm
      linarith
    have hu (j : ℕ) (hj : j < k) : p j ≤ (k-j)*bound j := by
      have hf' := boundary_upper p j (fun i hi => hp i (hi.trans hj))
        (fun u v huv hv => hs u v huv (hv.trans hj))
        (hleft j hj).le (hf.prefix hj.le)
      exact suffix_period hw hs (h := bound j) hf'
        ((bound_far k j hj.le).trans (by omega))
    have hW : spanW p k + 1 ≤ bound k := by
      unfold spanW
      conv_rhs => rw [bound_formula]
      rw [width_range, Nat.add_comm]
      apply Nat.add_le_add_left
      exact sum_le_sum fun j hj => (Nat.sub_le (p j) 1).trans (hu j (mem_range.mp hj))
    rcases le_or_gt (mass p k) 1 with h|h
    · exact failure_by_width hp h hf ((show Covers p k (3*bound k) from ⟨w,hw⟩).shrink
        (by omega))
    obtain ⟨i,hi,hl⟩ := density_gap hp (show Covers p k (3*bound k) from ⟨w,hw⟩)
      (by omega) h
    have hwid : spanW p k = _ := spanW_rest hi
    have hi' := hp i hi
    have hpi : (p i : ℚ) ≤ bound k := Nat.cast_le.mpr (by omega)
    have hwi : (width p (rest k i) + 1 : ℚ) ≤ bound k := by
      exact_mod_cast (show width p (rest k i) + 1 ≤ bound k by omega)
    have hprod := mul_le_mul hpi hwi (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr h.le)
    have hbq : (0:ℚ) < bound k := Nat.cast_pos.mpr hb
    have hδ := (lt_div_iff₀ (by positivity : (0:ℚ) < (bound k : ℚ)^2)).mp hd
    linarith

end
end Density

