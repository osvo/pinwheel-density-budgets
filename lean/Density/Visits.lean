import Density.Basic

/-!
If every h-block needs a member of the suffix of m agents, a repeat
occurs within m gaps of at most h slots each, starting at the first hit.
-/
namespace Density
open Finset

theorem hit_suffix {p : Periods} {k n j h : ℕ} {w : Word}
    (hw : Legal p k n w) (hj : ¬ Covers p j h) (a : ℕ) (ha : a+h ≤ n) :
    ∃ x, a ≤ x ∧ x < a+h ∧ j ≤ w x := by
  by_contra! H
  apply hj
  refine ⟨fun t => w (a+t), ?_, ?_⟩
  · exact fun t ht => H (a+t) (by omega) (by omega)
  intro u v huv hv he
  have := hw.2 (a+u) (a+v) (by omega) (by omega) he
  dsimp
  omega

theorem hit_chain {p : Periods} {k n j h m : ℕ} {w : Word}
    (hw : Legal p k n w) (hj : ¬ Covers p j h) (hm : (m+1)*h ≤ n) :
    ∃ x : ℕ → ℕ, (∀ t ≤ m, x t < n ∧ j ≤ w (x t)) ∧
      ∀ t < m, x t < x (t+1) ∧ x (t+1) ≤ x t + h := by
  have hh (a : ℕ) : ∃ u, a+h ≤ n → a ≤ u ∧ u < a+h ∧ j ≤ w u := by
    by_cases ha : a+h ≤ n
    · obtain ⟨u,hu⟩ := hit_suffix hw hj a ha
      exact ⟨u,fun _ => hu⟩
    exact ⟨0,fun ha' => (ha ha').elim⟩
  choose d hd using hh
  let x : ℕ → ℕ := Nat.rec (d 0) (fun _ u => d (u+1))
  have ih (t : ℕ) (ht : t ≤ m) : x t < (t+1)*h ∧ j ≤ w (x t) := by
    induction t with
    | zero =>
      have hb : (0+1)*h ≤ n := (Nat.mul_le_mul_right h (by omega : 0+1 ≤ m+1)).trans hm
      simpa [x] using (hd 0 (by simpa using hb)).2
    | succ t it =>
      have hprev := (it (by omega)).1
      have hb : (t+1+1)*h ≤ n := (Nat.mul_le_mul_right h (by omega : t+1+1 ≤ m+1)).trans hm
      rw [Nat.succ_mul] at hb ⊢
      have hu := hd (x t + 1) (by omega)
      change d (x t+1) < (t+1)*h + h ∧ j ≤ w (d (x t+1))
      exact ⟨by omega,hu.2.2⟩
  refine ⟨x, ?_, ?_⟩
  · intro t ht
    exact ⟨(ih t ht).1.trans_le ((Nat.mul_le_mul_right h (by omega : t+1 ≤ m+1)).trans hm),
           (ih t ht).2⟩
  intro t ht
  have hprev := (ih t ht.le).1
  have hb : (t+1+1)*h ≤ n := (Nat.mul_le_mul_right h (by omega : t+1+1 ≤ m+1)).trans hm
  rw [Nat.succ_mul] at hb
  have hu := hd (x t + 1) (by omega)
  change x t < d (x t+1) ∧ d (x t+1) ≤ x t + h
  omega

theorem chain_diff {m h : ℕ} {x : ℕ → ℕ}
    (hx : ∀ t < m, x t < x (t+1) ∧ x (t+1) ≤ x t + h)
    {u v : ℕ} (huv : u < v) (hv : v ≤ m) :
    x u < x v ∧ x v ≤ x u + (v-u)*h := by
  induction v with
  | zero => omega
  | succ v ih =>
    have H := hx v (by omega)
    by_cases e : u = v
    · simpa [e] using H
    have hi := ih (by omega) (by omega)
    rw [show v+1-u=v-u+1 by omega, Nat.succ_mul]
    omega

theorem suffix_period {p : Periods} {k n j h : ℕ} {w : Word}
    (hw : Legal p k n w) (hs : sorted p k) (hj : ¬ Covers p j h)
    (hn : (k-j+1)*h ≤ n) : p j ≤ (k-j)*h := by
  obtain ⟨x,hx,hc⟩ := hit_chain hw hj hn
  have hmap : Set.MapsTo (fun t => w (x t) - j)
      (↑(range (k-j+1)) : Set ℕ) (↑(range (k-j)) : Set ℕ) := by
    intro t ht
    have hu := hx t (Nat.le_of_lt_succ (mem_range.mp ht))
    have hb := hw.1 _ hu.1
    exact mem_range.mpr (by dsimp; omega)
  have hcard : #(range (k-j)) < #(range (k-j+1)) := by simp
  obtain ⟨u,hu,v,hv,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
  have h₁ : u ≤ k-j := Nat.le_of_lt_succ (mem_range.mp hu)
  have h₂ : v ≤ k-j := Nat.le_of_lt_succ (mem_range.mp hv)
  have H (r s : ℕ) (hrs : r < s) (hst : s ≤ k-j) (heq : w (x r) - j = w (x s) - j) :
      p j ≤ (k-j)*h := by
    have ha := hx r (by omega)
    have hb := hx s hst
    have hd := chain_diff hc hrs hst
    have hgap := hw.2 _ _ hd.1 hb.1 (by omega)
    have hper := hs j (w (x r)) ha.2 (hw.1 _ ha.1)
    have hle := Nat.mul_le_mul_right h (show s-r ≤ k-j by omega)
    omega
  rcases lt_or_gt_of_ne hne with h₃|h₃
  · exact H u v h₃ h₂ he
  exact H v u h₃ h₁ he.symm

end Density

