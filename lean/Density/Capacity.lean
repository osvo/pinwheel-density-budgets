import Density.Basic

/-!
Capacity and first-visit estimates. The endpoint m is the last slot of
a nonempty word, so the total number of slots is m+1.
-/
namespace Density
open Finset
noncomputable section

def uses (w : Word) (n i : ℕ) : Finset ℕ := (range n).filter (fun u => w u = i)

def slack (p : Periods) (w : Word) (m i : ℕ) : ℚ :=
  1 + (m : ℚ) / (p i : ℚ) - (#(uses w (m+1) i) : ℚ)

theorem uses_sum {p : Periods} {k n : ℕ} {w : Word} (hw : Legal p k n w) :
    ∑ i ∈ range k, (#(uses w n i) : ℚ) = (n : ℚ) := by
  unfold uses
  simp_rw [← sum_boole]
  rw [sum_comm]
  calc
    _ = ∑ _t ∈ range n, (1:ℚ) :=
      sum_congr rfl fun t ht => indicator_sum hw.1 (mem_range.mp ht)
    _ = _ := by simp

theorem visits_bound {p : Periods} {k m i a : ℕ} {w : Word}
    (hp : 0 < p i) (hw : Legal p k (m+1) w)
    (ha : ∀ u ∈ uses w (m+1) i, a ≤ u) :
    #(uses w (m+1) i) ≤ (m-a) / p i + 1 := by
  let g (u : ℕ) := (u-a) / p i
  have hf : Set.MapsTo g (↑(uses w (m+1) i)) (↑(range ((m-a) / p i + 1))) := by
    intro u hu
    have ht := mem_range.mp (mem_filter.mp hu).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  have hlt (u v : ℕ) (hu : u ∈ uses w (m+1) i) (hv : v ∈ uses w (m+1) i)
      (huv : u < v) : g u < g v := by
    have h₁ := mem_filter.mp hu
    have h₂ := mem_filter.mp hv
    have h := hw.2 u v huv (mem_range.mp h₂.1) (h₁.2.trans h₂.2.symm)
    rw [h₁.2] at h
    have h' := ha u hu
    have hdiv := Nat.div_le_div_right (c := p i) (show u-a+p i ≤ v-a by omega)
    rw [Nat.add_div_right _ hp] at hdiv
    exact hdiv
  have hinj : Set.InjOn g (↑(uses w (m+1) i)) := by
    intro u hu v hv e
    rcases lt_trichotomy u v with h|h|h
    · exact ((hlt u v hu hv h).ne e).elim
    · exact h
    exact ((hlt v u hv hu h).ne e.symm).elim
  simpa using card_le_card_of_injOn g hf hinj

theorem first_slack {p : Periods} {k m i a : ℕ} {w : Word}
    (hp : 0 < p i) (hw : Legal p k (m+1) w) (ham : a ≤ m)
    (ha : ∀ u ∈ uses w (m+1) i, a ≤ u) :
    (a : ℚ) / (p i : ℚ) ≤ slack p w m i := by
  have hnat := Nat.mul_le_mul_right (p i) (visits_bound hp hw ha)
  rw [Nat.add_mul, one_mul] at hnat
  have hv := Nat.div_mul_le_self (m-a) (p i)
  have hb : #(uses w (m+1) i)*p i + a ≤ m + p i := by omega
  have hq : (#(uses w (m+1) i) : ℚ)*(p i : ℚ) + a ≤ m + (p i : ℚ) := by exact_mod_cast hb
  have hpq := (Nat.cast_pos (α := ℚ)).mpr hp
  unfold slack
  field_simp
  linarith

theorem slack_nonneg {p : Periods} {k m i : ℕ} {w : Word}
    (hp : 0 < p i) (hw : Legal p k (m+1) w) : 0 ≤ slack p w m i := by
  simpa using first_slack hp hw (Nat.zero_le m) (fun u _ => Nat.zero_le u)

theorem multiple_slack {p : Periods} {k m i : ℕ} {w : Word}
    (hp : 0 < p i) (hw : Legal p k (m+1) w) (hd : p i ∣ m+1) :
    1 - (1:ℚ) / (p i : ℚ) ≤ slack p w m i := by
  have h := visits_bound hp hw (fun u _ => Nat.zero_le u)
  rw [Nat.sub_zero] at h
  have ht := Nat.mul_le_mul_right (p i) h
  have hd' := Nat.mul_div_cancel' hd
  have hle : m / p i < (m+1) / p i := by
    by_contra! hge
    have hq := Nat.mul_le_mul_left (p i) hge
    have hx := Nat.div_mul_le_self m (p i)
    rw [Nat.mul_comm (p i) (m / p i)] at hq
    omega
  have heq : #(uses w (m+1) i) * p i ≤ m+1 := by
    have ha := Nat.mul_le_mul_right (p i) (h.trans hle)
    rwa [Nat.mul_comm ((m+1) / p i), hd'] at ha
  have hq : (#(uses w (m+1) i) : ℚ) * p i ≤ (m:ℚ)+1 := by exact_mod_cast heq
  have hpq := (Nat.cast_pos (α := ℚ)).mpr hp
  unfold slack
  field_simp
  linarith

theorem excess_identity {p : Periods} {k m : ℕ} {w : Word} (hw : Legal p k (m+1) w)
    (ρ : ℚ) :
    (k : ℚ) - ((m+1 : ℚ) - m*ρ) =
      m*(ρ - mass p k) + ∑ i ∈ range k, slack p w m i := by
  unfold slack mass
  rw [sum_sub_distrib, sum_add_distrib, uses_sum hw, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_sub, mul_sum]
  simp only [← mul_div_assoc, mul_one]
  ring

theorem counting_bound {p : Periods} {k m : ℕ} {ρ : ℚ}
    (hp : valid p k) (hd : mass p k ≤ ρ) (hc : Covers p k (m+1)) :
    (m+1 : ℚ) - m*ρ ≤ k := by
  obtain ⟨w,hw⟩ := hc
  rw [← sub_nonneg, excess_identity hw ρ]
  exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hd))
    (sum_nonneg fun i hi => slack_nonneg (hp i (mem_range.mp hi)) hw)

end
end Density

