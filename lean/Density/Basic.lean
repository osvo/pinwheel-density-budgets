import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
An integer pinwheel cover is a word. We use the same sequence of
periods for all initial teams and only its first k entries for size k.
-/
namespace Density
open Finset
noncomputable section

abbrev Periods := ℕ → ℕ
abbrev Word := ℕ → ℕ
abbrev Signal := ℕ → ℚ

def valid (p : Periods) (k : ℕ) := ∀ i < k, 0 < p i

def mass (p : Periods) (k : ℕ) : ℚ := ∑ i ∈ range k, (1 : ℚ) / (p i : ℚ)

def sorted (p : Periods) (k : ℕ) := ∀ i j, i ≤ j → j < k → p i ≤ p j

def Legal (p : Periods) (k n : ℕ) (w : Word) : Prop :=
  (∀ i < n, w i < k) ∧
    ∀ i j, i < j → j < n → w i = w j → i + p (w i) ≤ j

def Covers (p : Periods) (k n : ℕ) : Prop := ∃ w, Legal p k n w

def Fails (p : Periods) (k : ℕ) : Prop := ∃ n, ¬Covers p k n

theorem Covers.shrink {p : Periods} {k n m : ℕ} (hc : Covers p k n)
    (hm : m ≤ n) : Covers p k m := by
  obtain ⟨w,hw,hs⟩ := hc
  exact ⟨w,fun i hi => hw i (hi.trans_le hm),
    fun i j hij hj => hs i j hij (hj.trans_le hm)⟩

theorem Fails.prefix {p : Periods} {k i : ℕ} (hf : Fails p k) (hi : i ≤ k) :
    Fails p i := by
  obtain ⟨n,hn⟩ := hf
  refine ⟨n,?_⟩
  rintro ⟨w,hw,hs⟩
  exact hn ⟨w,fun j hj => (hw j hj).trans_le hi,hs⟩

def indicator (w : Word) (i : ℕ) : Signal := fun t => if w t = i then 1 else 0

theorem indicator_sum {k n : ℕ} {w : Word} (hw : ∀ i < n, w i < k) {t : ℕ}
    (ht : t < n) : ∑ i ∈ range k, indicator w i t = 1 := by
  simp [indicator, hw t ht]

theorem window_at_most {p : Periods} {k n i a : ℕ} {w : Word}
    (hw : Legal p k n w) (ha : a + p i ≤ n) :
    (∑ t ∈ range (p i), indicator w i (a+t)) ≤ 1 := by
  by_cases h : ∃ t < p i, w (a+t) = i
  · obtain ⟨t,ht,he⟩ := h
    have uniq (u : ℕ) (hu : u < p i) (eq : w (a+u) = i) : u = t := by
      rcases lt_trichotomy u t with h|h|h
      · have H := hw.2 (a+u) (a+t) (by omega) (by omega) (eq.trans he.symm)
        rw [eq] at H
        omega
      · exact h
      have H := hw.2 (a+t) (a+u) (by omega) (by omega) (he.trans eq.symm)
      rw [he] at H
      omega
    rw [sum_eq_single_of_mem t (mem_range.mpr ht)]
    · simp [indicator, he]
    intro u hu hut
    have e : w (a+u) ≠ i := fun eq => hut (uniq u (mem_range.mp hu) eq)
    simp [indicator, e]
  push Not at h
  have : (∑ t ∈ range (p i), indicator w i (a+t)) = 0 := by
    refine sum_eq_zero ?_
    exact fun t ht => by simp [indicator, h t (mem_range.mp ht)]
  rw [this]
  norm_num

end
end Density

