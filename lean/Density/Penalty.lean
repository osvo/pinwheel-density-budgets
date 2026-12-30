import Density.Boundary

/-!
A quantitative gap above density one. Summing over translates lets an
empty window be charged once for every value of the complementary sum.
-/
namespace Density
open Finset
noncomputable section

theorem smooth_shift (p : Periods) (l : List ℕ) (f : Signal) (a t : ℕ) :
    smooth p l (fun x => f (x+t)) a = smooth p l f (a+t) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    have e : box (p i) (fun x => f (x+t)) =
        fun x => box (p i) f (x+t) := by
      funext x
      unfold box
      simp only [add_right_comm x _ t]
    rw [smooth, e, ih, smooth]

theorem one_penalty {p : Periods} {l : List ℕ} {f : Signal} {a r : ℕ} {c δ : ℚ}
    (hp : ∀ i ∈ l, 0 < p i) (hr : r = width p l)
    (hu : ∀ t ≤ 2*r, f (a+t) ≤ c) (hz : f (a+r) = 0)
    (hl : ∀ u ≤ r, c - smooth p l f (a+u) ≤ δ) :
    c ≤ (r+1 : ℚ)*δ := by
  let g (u : ℕ) : Signal := fun x => f (x+u)
  have hav : ∀ t ≤ width p l, (∑ u ∈ range (r+1), g u (a+t)) ≤ (r:ℚ)*c := by
    intro t ht
    have h₁ : ∀ u ∈ range (r+1), 0 ≤ c - g u (a+t) := by
      intro u hm
      have h := mem_range.mp hm
      apply sub_nonneg.mpr
      unfold g
      rw [add_assoc]
      exact hu _ (by omega)
    have h₂ := single_le_sum h₁ (mem_range.mpr (show r-t < r+1 by omega))
    rw [sum_sub_distrib] at h₂
    have h₃ : g (r-t) (a+t) = 0 := by
      unfold g
      rwa [show a+t+(r-t)=a+r by omega]
    rw [h₃, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h₂
    linarith
  have hhi := (smooth_bound (a := a) (f := fun t => ∑ u ∈ range (r+1), g u t) hp hav).1
  rw [smooth_sum] at hhi
  have hle (u : ℕ) (he : u ∈ range (r+1)) : c - smooth p l (g u) a ≤ δ := by
    unfold g
    rw [smooth_shift]
    exact hl u (Nat.le_of_lt_succ (mem_range.mp he))
  have hsum := sum_le_sum hle
  rw [sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at hsum
  linarith

theorem box_or_zero {p : Periods} {k i a n : ℕ} {w : Word}
    (hw : Legal p k n w) (ha : a + p i ≤ n) :
    box (p i) (indicator w i) a = 1 / (p i : ℚ) ∨ box (p i) (indicator w i) a = 0 := by
  have hu := window_at_most hw ha
  by_cases h : ∃ t < p i, w (a+t) = i
  · obtain ⟨t,ht,he⟩ := h
    have hl : (1:ℚ) ≤ ∑ u ∈ range (p i), indicator w i (a+u) := by
      have h' := single_le_sum (s := range (p i)) (f := fun u => indicator w i (a+u))
        (fun u _ => by unfold indicator; split <;> norm_num) (mem_range.mpr ht)
      simpa [indicator, he] using h'
    left
    unfold box
    rw [le_antisymm hu hl]
  push Not at h
  right
  have he : (∑ u ∈ range (p i), indicator w i (a+u)) = 0 := by
    exact sum_eq_zero fun t ht => by simp [indicator, h t (mem_range.mp ht)]
  rw [box,he,zero_div]

theorem local_loss {p : Periods} {k i a n : ℕ} {w : Word}
    (hp : valid p k) (hw : Legal p k n w) (ha : a + spanW p k < n) (hi : i < k) :
    1 / (p i : ℚ) - smooth p (rest k i) (box (p i) (indicator w i)) a ≤ mass p k - 1 := by
  have h : ∀ j ∈ range k, 0 ≤
      1 / (p j : ℚ) - smooth p (List.range k) (indicator w j) a :=
    fun j hj => sub_nonneg.mpr (member_bound hp hw ha (mem_range.mp hj)).1
  have hle := single_le_sum h (mem_range.mpr hi)
  rw [sum_sub_distrib, total_one hp hw ha, smooth_rest hi] at hle
  exact hle

theorem density_gap {p : Periods} {k n : ℕ} (hp : valid p k) (hc : Covers p k n)
    (hn : 3 * spanW p k < n) (hd : 1 < mass p k) :
    ∃ i < k, 1 ≤ (mass p k - 1) * (p i : ℚ) * (width p (rest k i) + 1 : ℚ) := by
  obtain ⟨w,hw⟩ := hc
  let W := spanW p k
  change 3*W < n at hn
  by_contra! hb
  have ht (i : ℕ) (hi : i < k) :
      smooth p (List.range k) (indicator w i) W = 1 / (p i : ℚ) := by
    let r := width p (rest k i)
    have hp' := hp i hi
    have hs : W = p i - 1 + r := spanW_rest hi
    rw [smooth_rest hi]
    apply smooth_const (hp.of_rest i)
    intro t htr
    change t ≤ r at htr
    rcases box_or_zero (i := i) (a := W+t) hw (by omega) with h|h
    · exact h
    let a := W+t-r
    have ha : a+r = W+t := by unfold a; omega
    rw [← ha] at h
    have hl (u : ℕ) (hu : u ≤ r) :
        1 / (p i : ℚ) - smooth p (rest k i) (box (p i) (indicator w i)) (a+u)
          ≤ mass p k - 1 :=
      local_loss hp hw (by change a+u+W < n; omega) hi
    have hu (u : ℕ) (hu' : u ≤ 2*r) :
        box (p i) (indicator w i) (a+u) ≤ 1 / (p i : ℚ) :=
      div_le_div_of_nonneg_right (window_at_most hw (by omega)) (by positivity)
    have hle := one_penalty (hp.of_rest i) rfl hu h hl
    have hpq : (0:ℚ) < p i := by exact_mod_cast hp'
    have h₁ := (div_le_iff₀ hpq).mp hle
    have h₂ := hb i hi
    change (mass p k - 1) * (p i : ℚ) * (r+1 : ℚ) < 1 at h₂
    exfalso
    linarith
  have htot := total_one hp hw (a := W) (by change W+W < n; omega)
  rw [sum_congr rfl (fun i hi => ht i (mem_range.mp hi))] at htot
  exact hd.ne htot.symm

end
end Density

