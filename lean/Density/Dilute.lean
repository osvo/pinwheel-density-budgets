import Density.Boundary

/-!
Prepending period two doubles the first missed length and halves
the excess over density one. The period of every old agent is doubled.
-/
namespace Density
open Finset

def dilute (p : Periods) : Periods
  | 0 => 2
  | i+1 => 2*p i

theorem dilute_valid {p : Periods} {k : ℕ} (hp : valid p k) :
    valid (dilute p) (k+1) := by
  intro i hi
  cases i with
  | zero => exact (by decide : 0 < 2)
  | succ i => exact Nat.mul_pos (by decide) (hp i (by omega))

theorem dilute_sorted {p : Periods} {k : ℕ} (hp : valid p k) (hs : sorted p k) :
    sorted (dilute p) (k+1) := by
  intro i j hij hj
  cases j with
  | zero => rw [show i=0 by omega]
  | succ j =>
    cases i with
    | zero => have h := hp j (by omega); simp only [dilute]; omega
    | succ i => exact Nat.mul_le_mul_left 2 (hs i j (by omega) (by omega))

theorem dilute_mass (p : Periods) (k : ℕ) :
    mass (dilute p) (k+1) = (1 + mass p k) / 2 := by
  unfold mass
  rw [sum_range_succ', add_div, sum_div]
  have h i : (1 : ℚ) / (dilute p (i+1) : ℚ) = 1 / (p i : ℚ) / 2 := by
    rw [dilute, Nat.cast_mul, Nat.cast_ofNat, div_div, mul_comm]
  simp only [h]
  rw [add_comm]
  rfl

theorem dilute_lift {p : Periods} {k n : ℕ} (hc : Covers p k n) :
    Covers (dilute p) (k+1) (2*n+1) := by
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
  rw [dilute]
  omega

theorem dilute_drop {p : Periods} {k n : ℕ} (hc : Covers (dilute p) (k+1) (2*n)) :
    Covers p k n := by
  cases n with
  | zero => exact ⟨fun _ => 0,fun i hi => by omega,fun _ j _ hj => by omega⟩
  | succ m =>
    obtain ⟨w,hw⟩ := hc
    have h₀ : ¬ Covers (dilute p) 1 2 := by
      rintro ⟨v,hv⟩
      have h₁ := hv.1 0 (by decide)
      have h₂ := hv.1 1 (by decide)
      have h₃ := hv.2 0 1 (by decide) (by decide) (by omega)
      rw [show v 0 = 0 by omega, dilute] at h₃
      omega
    obtain ⟨x,hx,hr⟩ := hit_chain (m := m) hw h₀ (by omega)
    refine ⟨fun t => w (x t) - 1, ?_, ?_⟩
    · intro i hi
      have ha := hx i (by omega)
      have hb := hw.1 _ ha.1
      dsimp only
      omega
    intro i j hij hj he
    dsimp only at he ⊢
    have ha := hx i (by omega)
    have hb := hx j (by omega)
    have ht := chain_diff hr hij (by omega)
    have hg := hw.2 _ _ ht.1 hb.1 (by omega)
    have eq : dilute p (w (x i)) = 2*p (w (x i)-1) := by
      conv_lhs => rw [show w (x i) = w (x i)-1+1 by omega]
      rfl
    rw [eq] at hg
    omega

theorem dilute_once {p : Periods} {k n : ℕ} (hc : Covers p k n)
    (hn : ¬ Covers p k (n+1)) :
    Covers (dilute p) (k+1) (2*n+1) ∧ ¬ Covers (dilute p) (k+1) (2*n+2) :=
  ⟨dilute_lift hc, fun hf => hn (dilute_drop (by rwa [Nat.mul_add, Nat.mul_one]))⟩

theorem dilute_many {p : Periods} {k n : ℕ} (hp : valid p k) (hs : sorted p k)
    (hc : Covers p k n) (hn : ¬ Covers p k (n+1)) (d : ℕ) :
    ∃ q, valid q (k+d) ∧ sorted q (k+d) ∧
      mass q (k+d) = 1 + (mass p k - 1) / (2:ℚ)^d ∧
      Covers q (k+d) (2^d*(n+1)-1) ∧ ¬ Covers q (k+d) (2^d*(n+1)) := by
  induction d with
  | zero => exact ⟨p, hp, hs, by simp, by simpa using hc, by simpa using hn⟩
  | succ d ih =>
    obtain ⟨q,hq,ho,hd,hy,hz⟩ := ih
    have hpos : 0 < 2^d*(n+1) := by positivity
    have h₁ : 2^d*(n+1)-1+1 = 2^d*(n+1) := by omega
    have h₂ := dilute_once hy (by rwa [h₁])
    refine ⟨dilute q, dilute_valid hq, dilute_sorted hq ho, ?_, ?_, ?_⟩
    · rw [← Nat.add_assoc, dilute_mass, hd, pow_succ]
      field_simp
      ring
    · rw [pow_succ', Nat.mul_assoc]
      convert h₂.1 using 1 <;> omega
    rw [pow_succ', Nat.mul_assoc]
    convert h₂.2 using 2 <;> omega

end Density

