import Density.Capacity

/-!
Small excess forces a divisor near the reciprocal budget. The endpoint
is m, so the word has m + 1 slots. H is a positive integer.
-/
namespace Density
open Finset
noncomputable section

theorem remainder_le_slack {p : Periods} {k m i : ℕ} {w : Word}
    (hp : 0 < p i) (hw : Legal p k (m+1) w) :
    ((m % p i : ℕ) : ℚ) ≤ slack p w m i * (p i : ℚ) := by
  have h := visits_bound hp hw (fun u _ => Nat.zero_le u)
  rw [Nat.sub_zero] at h
  have ha := Nat.mul_le_mul_left (p i) h
  rw [Nat.mul_add, Nat.mul_one] at ha
  have hb := Nat.mod_add_div m (p i)
  have he : m % p i + p i * #(uses w (m+1) i) ≤ m + p i := by omega
  have hq : ((m % p i : ℕ) : ℚ) + (p i : ℚ) * #(uses w (m+1) i) ≤
      (m : ℚ) + p i := by exact_mod_cast he
  have hpq := (Nat.cast_pos (α := ℚ)).mpr hp
  unfold slack
  field_simp
  linarith

private theorem charge_label {p : Periods} {k m i H : ℕ} {w : Word} {ρ : ℚ}
    (hp : 0 < p i) (hw : Legal p k (m+1) w) (hr : 0 < ρ)
    (hm : 2*H ≤ m) (hb : (p i : ℚ)*ρ ≤ 16*H → 2*H < m % p i) :
    16*(H : ℚ) * (1/(p i : ℚ)) ≤ 8 * slack p w m i +
          ρ * (#(uses w (2*H+1) i) : ℚ) := by
  have hpq := (Nat.cast_pos (α := ℚ)).mpr hp
  have hs := slack_nonneg hp hw
  have hu : 0 ≤ ρ * (#(uses w (2*H+1) i) : ℚ) := by positivity
  by_cases h₁ : (p i : ℚ)*ρ ≤ 16*H
  · have ha : 2*(H : ℚ) ≤ ((m % p i : ℕ) : ℚ) := by exact_mod_cast (hb h₁).le
    have he := ha.trans (remainder_le_slack hp hw)
    apply le_trans _ (le_add_of_nonneg_right hu)
    field_simp
    linarith
  by_cases h₂ : (uses w (2*H+1) i).Nonempty
  · have hq : (1 : ℚ) ≤ (#(uses w (2*H+1) i) : ℚ) := by
      exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr h₂)
    apply le_trans _ (le_add_of_nonneg_left (show 0 ≤ 8 * slack p w m i by positivity))
    apply le_trans _ (le_mul_of_one_le_right hr.le hq)
    field_simp
    linarith
  have ha (u : ℕ) (hu' : u ∈ uses w (m+1) i) : 2*H ≤ u := by
    by_contra! h
    exact h₂ ⟨u, mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hu').2⟩⟩
  have he := first_slack hp hw hm ha
  push_cast at he
  apply le_trans _ (le_add_of_nonneg_right hu)
  rw [div_le_iff₀ hpq] at he
  field_simp
  linarith

theorem divisor_required {p : Periods} {k m H : ℕ} {w : Word} {ρ : ℚ}
    (hp : valid p k) (hw : Legal p k (m+1) w)
    (hr : 0 < ρ) (hd : mass p k ≤ ρ)
    (hH : 1 ≤ H) (hm : 4*H ≤ m)
    (he : (k : ℚ) - ((m+1 : ℚ) - m*ρ) ≤ H*ρ) :
    ∃ i < k, 1 ≤ (p i : ℚ)*ρ ∧ (p i : ℚ)*ρ ≤ 16*H ∧
      ∃ s ≤ 2*H, p i ∣ m-s := by
  rw [excess_identity hw ρ] at he
  have hsn : 0 ≤ ∑ i ∈ range k, slack p w m i :=
    sum_nonneg fun i hi => slack_nonneg (hp i (mem_range.mp hi)) hw
  have hq : 4*(H : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hq' : (1:ℚ) ≤ H := by exact_mod_cast hH
  have hm' := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hd)
  have he' : (∑ i ∈ range k, slack p w m i) ≤ H*ρ :=
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hd))).trans he
  by_contra hnone
  have bad (i : ℕ) (hi : i ∈ range k) (hu : (p i : ℚ)*ρ ≤ 16*H) : 2*H < m % p i := by
    by_contra! hbad
    have hi' := mem_range.mp hi
    have hsingle : 1/(p i : ℚ) ≤ mass p k :=
      single_le_sum (f := fun j => 1/(p j : ℚ)) (fun j _ => by positivity) hi
    have hlo := (div_le_iff₀ ((Nat.cast_pos (α := ℚ)).mpr (hp i hi'))).mp (hsingle.trans hd)
    exact hnone ⟨i,hi',by linarith,hu,m % p i,hbad,Nat.dvd_sub_mod m⟩
  have hsum := sum_le_sum (s := range k)
      (fun i hi => charge_label (hp i (mem_range.mp hi)) hw hr
        (by omega : 2*H ≤ m) (bad i hi))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  have hw' : Legal p k (2*H+1) w :=
    ⟨fun i hi => hw.1 i (by omega),
      fun i j hij hj e => hw.2 i j hij (by omega) e⟩
  rw [uses_sum hw'] at hsum
  push_cast at hsum
  change 16 * (H : ℚ) * mass p k ≤ _ at hsum
  have hx : ρ ≤ (H : ℚ)*ρ := le_mul_of_one_le_left hr.le hq'
  linarith

end
end Density
