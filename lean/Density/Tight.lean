import Density.Average

/-!
A cover of the full support forces density at least one. At equality every
window in the support contains exactly one visit of the corresponding label.
-/
namespace Density
open Finset
noncomputable section

def spanW (p : Periods) (k : ℕ) := width p (List.range k)

def rest (k i : ℕ) := (List.range k).erase i

theorem valid.of_range {p : Periods} {k : ℕ} (hp : valid p k) :
    ∀ i ∈ List.range k, 0 < p i := fun i hi => hp i (List.mem_range.mp hi)

theorem valid.of_rest {p : Periods} {k : ℕ} (hp : valid p k) (i : ℕ) :
    ∀ j ∈ rest k i, 0 < p j := fun j hj => hp.of_range j (List.mem_of_mem_erase hj)

theorem spanW_rest {p : Periods} {k i : ℕ} (hi : i < k) :
    spanW p k = p i - 1 + width p (rest k i) :=
  (width_perm p (List.perm_cons_erase (List.mem_range.mpr hi))).trans (width_cons ..)

theorem smooth_rest {p : Periods} {k i : ℕ} (hi : i < k) (f : Signal) :
    smooth p (List.range k) f = smooth p (rest k i) (box (p i) f) :=
  smooth_perm p (List.perm_cons_erase (List.mem_range.mpr hi)) f

theorem member_bound {p : Periods} {k n i a : ℕ} {w : Word}
    (hp : valid p k) (hw : Legal p k n w) (ha : a + spanW p k < n) (hi : i < k) :
    smooth p (List.range k) (indicator w i) a ≤ (1 : ℚ) / (p i : ℚ) ∧
    (smooth p (List.range k) (indicator w i) a = (1 : ℚ) / (p i : ℚ) ↔
      ∀ t ≤ width p (rest k i), box (p i) (indicator w i) (a+t) = (1 : ℚ) / (p i : ℚ)) := by
  rw [smooth_rest hi]
  apply smooth_bound (hp.of_rest i)
  intro t ht
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hs : spanW p k = _ := spanW_rest hi
  exact window_at_most hw (by omega)

theorem total_one {p : Periods} {k n a : ℕ} {w : Word}
    (hp : valid p k) (hw : Legal p k n w) (ha : a + spanW p k < n) :
    ∑ i ∈ range k, smooth p (List.range k) (indicator w i) a = 1 := by
  rw [← smooth_sum]
  apply smooth_const hp.of_range
  intro t ht
  change t ≤ spanW p k at ht
  exact indicator_sum hw.1 (by omega)

theorem density_necessary {p : Periods} {k n : ℕ} (hp : valid p k)
    (hc : Covers p k n) (hn : spanW p k < n) : 1 ≤ mass p k := by
  obtain ⟨w,hw⟩ := hc
  have ha : 0 + spanW p k < n := by omega
  rw [← total_one hp hw ha]
  exact sum_le_sum fun i hi => (member_bound hp hw ha (mem_range.mp hi)).1

theorem all_tight {p : Periods} {k n a : ℕ} {w : Word}
    (hp : valid p k) (hw : Legal p k n w) (ha : a + spanW p k < n)
    (hd : mass p k ≤ 1) {i : ℕ} (hi : i < k) :
    ∀ t ≤ width p (rest k i), box (p i) (indicator w i) (a+t) = (1 : ℚ) / (p i : ℚ) := by
  have hu : ∀ j ∈ range k, smooth p (List.range k) (indicator w j) a ≤ (1 : ℚ) / (p j : ℚ) :=
    fun j hj => (member_bound hp hw ha (mem_range.mp hj)).1
  have he : ∑ j ∈ range k, smooth p (List.range k) (indicator w j) a =
      ∑ j ∈ range k, (1 : ℚ) / (p j : ℚ) :=
    le_antisymm (sum_le_sum hu) ((total_one hp hw ha).symm ▸ hd)
  exact (member_bound hp hw ha hi).2.mp ((sum_eq_sum_iff_of_le hu).mp he i (mem_range.mpr hi))

end
end Density

