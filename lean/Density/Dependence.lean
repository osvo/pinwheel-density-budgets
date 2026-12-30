import Density.Basic

/-!
The finite product estimate for shifted divisibility tests. Each independent
row has a uniform finite sample space. For each outcome, at most one
column can be positive. In the application, a row is a prime and a column
is a shift. The entries are truncated valuations. The input functions on
columns are nonnegative and cannot increase upon replacing a zero entry.

No equidistribution or analytic divisor estimate is assumed or proved here.
-/
namespace Density
open Finset
noncomputable section

namespace Shifts

structure Row where
  size : ℕ
  positive : 0 < size
  entry : ℕ → ℕ → ℕ
  sparse : ∀ u < size, ∀ i j : ℕ, i ≠ j → entry u i = 0 ∨ entry u j = 0

def avg (r : Row) (f : ℕ → ℚ) : ℚ :=
  (∑ u ∈ range r.size, f u) / (r.size : ℚ)

theorem avg_mono (r : Row) {f g : ℕ → ℚ}
    (h : ∀ u < r.size, f u ≤ g u) : avg r f ≤ avg r g :=
  div_le_div_of_nonneg_right (sum_le_sum fun u hu => h u (mem_range.mp hu))
    (Nat.cast_nonneg _)

theorem avg_const (r : Row) (x : ℚ) : avg r (fun _ => x) = x := by
  have hp := (Nat.cast_pos (α := ℚ)).mpr r.positive
  simp only [avg, sum_const, card_range, nsmul_eq_mul]
  field_simp

theorem avg_pos (r : Row) {f : ℕ → ℚ} (h : ∀ u, 0 ≤ f u) : 0 ≤ avg r f := by
  rw [← avg_const r 0]
  exact avg_mono r (fun u _ => h u)

private theorem pair_bound (r : Row) (f g : ℕ → ℚ) (a b : ℚ)
    (hf : ∀ u < r.size, f u ≤ a) (hg : ∀ u < r.size, g u ≤ b)
    (he : ∀ u < r.size, f u = a ∨ g u = b) :
    avg r (fun u => f u * g u) ≤ avg r f * avg r g := by
  have h₁ : avg r f ≤ a := (avg_mono r hf).trans_eq (avg_const r a)
  have h₂ : avg r g ≤ b := (avg_mono r hg).trans_eq (avg_const r b)
  have eq : avg r (fun u => f u * g u) =
      a * avg r g + b * avg r f - a*b := by
    have ha : (∑ u ∈ range r.size, f u * g u) =
        ∑ u ∈ range r.size, (a*g u + b*f u - a*b) := by
      refine sum_congr rfl ?_
      intro u hu
      rcases he u (mem_range.mp hu) with h|h <;> rw [h] <;> ring
    unfold avg
    rw [ha, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_const, card_range, nsmul_eq_mul]
    have hp := (Nat.cast_pos (α := ℚ)).mpr r.positive
    field_simp
  rw [eq]
  linarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

private theorem prod_bounds {f g : ℕ → ℚ}
    (hp : ∀ i, 0 ≤ f i) (he : ∀ i, f i ≤ g i) (s : Finset ℕ) :
    0 ≤ ∏ i ∈ s, f i ∧ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact ⟨mul_nonneg (hp a) ih.1,
      mul_le_mul (he a) ih.2 ih.1 ((hp a).trans (he a))⟩

theorem row_bound (r : Row) (s : Finset ℕ) (f : ℕ → ℕ → ℚ)
    (hp : ∀ i v, 0 ≤ f i v) (hd : ∀ i v, f i v ≤ f i 0) :
    avg r (fun u => ∏ i ∈ s, f i (r.entry u i)) ≤
      ∏ i ∈ s, avg r (fun u => f i (r.entry u i)) := by
  induction s using Finset.induction_on with
  | empty => simp [avg_const]
  | @insert a s ha ih =>
    simp_rw [prod_insert ha]
    refine le_trans (pair_bound r _ _ (f a 0) (∏ i ∈ s, f i 0)
      (fun u _ => hd a _) ?_ ?_) (mul_le_mul_of_nonneg_left ih
        (avg_pos r (fun u => hp a _)))
    · intro u _
      exact (prod_bounds (f := fun i => f i (r.entry u i)) (g := fun i => f i 0)
        (fun i => hp i _) (fun i => hd i _) s).2
    intro u hu
    by_cases h : r.entry u a = 0
    · left
      rw [h]
    right
    refine prod_congr rfl ?_
    intro i hi
    have eq : r.entry u i = 0 := (r.sparse u hu a i (fun e => ha (e.symm ▸ hi))).resolve_left h
    rw [eq]

abbrev Columns := ℕ → List ℕ
abbrev Test := List ℕ → ℚ

def Good (f : Test) : Prop :=
  (∀ ys, 0 ≤ f ys) ∧
    ∀ pre ys v, f (pre ++ v :: ys) ≤ f (pre ++ 0 :: ys)

def reduce (r : Row) (i : ℕ) (f : Test) : Test :=
  fun ys => avg r (fun u => f (r.entry u i :: ys))

theorem Good.reduce_row {f : Test} (hg : Good f) (r : Row) (i : ℕ) :
    Good (reduce r i f) := by
  refine ⟨fun ys => avg_pos r (fun _ => hg.1 _), ?_⟩
  intro pre ys v
  apply avg_mono
  exact fun u _ => hg.2 (r.entry u i :: pre) ys v

def reduce_all (r : Row) (f : Columns → ℚ) : Columns → ℚ :=
  fun ys => avg r (fun u => f (fun i => r.entry u i :: ys i))

def joint : List Row → (Columns → ℚ) → ℚ
  | [], f => f (fun _ => [])
  | r :: rs, f => joint rs (reduce_all r f)

def marginal (i : ℕ) : List Row → Test → ℚ
  | [], f => f []
  | r :: rs, f => marginal i rs (reduce r i f)

theorem joint_mono (rs : List Row) (f g : Columns → ℚ)
    (h : ∀ ys, f ys ≤ g ys) : joint rs f ≤ joint rs g := by
  induction rs generalizing f g with
  | nil => exact h _
  | cons r rs ih =>
    exact ih _ _ fun _ => avg_mono r (fun _ _ => h _)

theorem product_bound (rs : List Row) (s : Finset ℕ) (f : ℕ → Test)
    (hg : ∀ i, Good (f i)) :
    joint rs (fun ys => ∏ i ∈ s, f i (ys i)) ≤
      ∏ i ∈ s, marginal i rs (f i) := by
  induction rs generalizing f with
  | nil => simp [joint, marginal]
  | cons r rs ih =>
    simp only [joint, marginal]
    refine le_trans (joint_mono rs _ (fun ys => ∏ i ∈ s, reduce r i (f i) (ys i)) ?_)
      (ih (fun i => reduce r i (f i)) (fun i => (hg i).reduce_row r i))
    intro ys
    exact row_bound r s (fun i v => f i (v :: ys i))
      (fun i v => (hg i).1 _) (fun i v => (hg i).2 [] _ _)

end Shifts
end
end Density
