import Density.Basic

/-! An odd-indexed Fibonacci number and its two summation formulas. -/
namespace Density
open Finset

def bound (k : ℕ) := Nat.fib (2*k+1)

@[simp] theorem bound_zero : bound 0 = 1 := by simp [bound]

theorem bound_add (k : ℕ) : bound (k+1) = bound k + Nat.fib (2*k+2) := by
  unfold bound
  rw [show 2*(k+1)+1=2*k+1+2 by omega, Nat.fib_add_two]

theorem bound_twice (k : ℕ) : 2 * bound k ≤ bound (k+1) := by
  rw [bound_add, Nat.fib_add_two]
  unfold bound
  omega

theorem bound_pos (k : ℕ) : 0 < bound k := by
  induction k with
  | zero => simp
  | succ k ih => have := bound_twice k; omega

theorem bound_far (k j : ℕ) (hj : j ≤ k) : (k-j+1)*bound j ≤ bound k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  have H (n : ℕ) : (n+1)*bound j ≤ bound (j+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ha := bound_twice (j+n)
      have hb : bound j ≤ (n+1)*bound j := by rw [Nat.add_mul, one_mul]; omega
      rw [Nat.succ_mul]
      change (n+1)*bound j + bound j ≤ bound (j+n+1)
      omega
  simpa using H m

theorem sum_bound (k : ℕ) : ∑ i ∈ range k, bound i = Nat.fib (2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, show 2*(k+1) = 2*k+2 by omega, Nat.fib_add_two]
    rfl

theorem bound_formula (k : ℕ) :
    bound k = 1 + ∑ i ∈ range k, (k-i)*bound i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hinc : ∑ i ∈ range (k+1), (k+1-i)*bound i =
        (∑ i ∈ range (k+1), (k-i)*bound i) + ∑ i ∈ range (k+1), bound i := by
      rw [← sum_add_distrib]
      refine sum_congr rfl ?_
      intro i hi
      have := mem_range.mp hi
      rw [show k+1-i = (k-i)+1 by omega, Nat.succ_mul]
    rw [bound_add, hinc, sum_bound, sum_range_succ, ← add_assoc,
        show 2*(k+1)=2*k+2 by omega]
    simp only [Nat.sub_self, zero_mul, add_zero]
    rw [← ih]

end Density

