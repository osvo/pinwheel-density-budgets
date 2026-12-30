import Density.Tight

/-!
Move the averaging interval one slot. If all agents are blocked, all
the new final windows are still tight, contradicting the blank last slot.
-/
namespace Density
open Finset
noncomputable section

theorem append_label {p : Periods} {k n i : ℕ} {w : Word}
    (hw : Legal p k n w) (h : ∀ t < n, w t = i → t + p i ≤ n) :
    Legal p (max k (i+1)) (n+1) (fun t => if t < n then w t else i) := by
  constructor
  · intro t ht
    dsimp only
    split
    · exact lt_of_lt_of_le (hw.1 t (by omega)) (le_max_left ..)
    omega
  intro u v huv hv he
  have hu : u < n := by omega
  simp only [if_pos hu] at he ⊢
  by_cases hvn : v < n
  · rw [if_pos hvn] at he
    exact hw.2 u v huv hvn he
  rw [if_neg hvn] at he
  rw [he, show v = n by omega]
  exact h u hu he

theorem last_box {p : Periods} {k i n a : ℕ} {w : Word}
    (hw : Legal p k (n+1) w) (ha : a + p i = n+1)
    (hb : ∃ t < n, w t = i ∧ n < t + p i) :
    box (p i) (indicator w i) a = (1 : ℚ) / (p i : ℚ) := by
  obtain ⟨t,ht,he,htp⟩ := hb
  have hlow : (1 : ℚ) ≤ ∑ u ∈ range (p i), indicator w i (a+u) := by
    have h := single_le_sum (s := range (p i)) (f := fun u => indicator w i (a+u))
       (fun u _ => by unfold indicator; split <;> norm_num)
       (mem_range.mpr (show t-a < p i by omega))
    simpa [show a+(t-a) = t by omega, indicator, he] using h
  unfold box
  rw [le_antisymm (window_at_most hw ha.le) hlow]

theorem no_blank {p : Periods} {k n : ℕ} {w : Word}
    (hp : valid p k) (hd : mass p k ≤ 1) (hn : spanW p k < n)
    (hw : Legal p k n w) (hv : Legal p (k+1) (n+1) w) (he : w n = k)
    (hblock : ∀ i < k, ∃ t < n, w t = i ∧ n < t + p i) : False := by
  let a := n - 1 - spanW p k
  have ha : a + spanW p k + 1 = n := by unfold a; omega
  have H (i : ℕ) (hi : i < k) :
      smooth p (List.range k) (indicator w i) (a+1) = (1 : ℚ) / (p i : ℚ) := by
    rw [smooth_rest hi]
    apply smooth_const (hp.of_rest i)
    intro t ht
    by_cases hl : t < width p (rest k i)
    · rw [show a+1+t = a+(t+1) by omega]
      exact all_tight hp hw (a := a) (by omega) hd hi _ hl
    have hs : spanW p k = _ := spanW_rest hi
    have hi' := hp i hi
    apply last_box hv _ (hblock i hi)
    omega
  let f : Signal := fun x => ∑ i ∈ range k, indicator w i x
  have heq : smooth p (List.range k) f (a+1) = 1 := by
    unfold f
    rw [smooth_sum, sum_congr rfl (fun i h => H i (mem_range.mp h))]
    exact le_antisymm hd (density_necessary hp ⟨w,hw⟩ hn)
  have hzero : f n = 0 := by simp [f, indicator, he]
  have hle : ∀ t ≤ width p (List.range k), f (a+1+t) ≤ 1 := by
    intro t ht
    change t ≤ spanW p k at ht
    by_cases h : a+1+t = n
    · rw [h, hzero]
      norm_num
    exact (indicator_sum hw.1 (t := a+1+t) (by omega)).le
  have hc := (smooth_bound hp.of_range hle).2.mp heq (spanW p k) le_rfl
  rw [show a+1+spanW p k = n by omega, hzero] at hc
  norm_num at hc

theorem extend_cover {p : Periods} {k n : ℕ}
    (hp : valid p k) (hd : mass p k ≤ 1) (hn : spanW p k < n)
    (hc : Covers p k n) : Covers p k (n+1) := by
  obtain ⟨w,hw⟩ := hc
  by_cases h : ∃ i < k, ∀ t < n, w t = i → t + p i ≤ n
  · obtain ⟨i,hi,he⟩ := h
    have hv := append_label hw he
    rw [max_eq_left hi] at hv
    exact ⟨_,hv⟩
  push Not at h
  let v := fun t => if t < n then w t else k
  have hv : Legal p (k+1) (n+1) v := by
    have H : ∀ t < n, w t = k → t + p k ≤ n :=
      fun t ht he => ((hw.1 t ht).ne he).elim
    simpa only [max_eq_right (show k ≤ k+1 by omega)] using append_label hw (i := k) H
  have hv' : Legal p k n v := by
    refine ⟨fun t ht => by simpa [v,ht] using hw.1 t ht,
      fun i j hij hj => hv.2 i j hij (by omega)⟩
  exfalso
  apply no_blank hp hd hn hv' hv (by simp [v])
  intro i hi
  obtain ⟨t,ht,he,hb⟩ := h i hi
  exact ⟨t,ht,by simp [v,ht,he],hb⟩

theorem failure_by_width {p : Periods} {k : ℕ}
    (hp : valid p k) (hd : mass p k ≤ 1) (hf : Fails p k) :
    ¬ Covers p k (spanW p k + 1) := by
  intro hc
  have h (m : ℕ) : Covers p k (spanW p k + 1 + m) := by
    induction m with
    | zero => exact hc
    | succ m ih => exact extend_cover (n := spanW p k + 1 + m) hp hd (by omega) ih
  obtain ⟨n,hn⟩ := hf
  exact hn ((h n).shrink (by omega))

end
end Density

