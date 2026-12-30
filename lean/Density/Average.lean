import Density.Basic

/-!
Averages of translates of a signal.  The full support statement includes
both endpoints.  The operators commute even for nonpositive input data.
-/
namespace Density
open Finset
noncomputable section

def box (b : ℕ) (f : Signal) : Signal := fun a => (∑ t ∈ range b, f (a+t)) / (b : ℚ)

def smooth (p : Periods) : List ℕ → Signal → Signal
  | [], f => f
  | i :: l, f => smooth p l (box (p i) f)

def width (p : Periods) (l : List ℕ) : ℕ := (l.map fun i => p i - 1).sum

theorem width_cons (p : Periods) (i : ℕ) (l : List ℕ) :
    width p (i :: l) = p i - 1 + width p l := by simp [width]

theorem width_perm {l m : List ℕ} (p : Periods) (h : l.Perm m) :
    width p l = width p m := (h.map (fun i => p i - 1)).sum_eq

theorem width_range (p : Periods) (k : ℕ) :
    width p (List.range k) = ∑ i ∈ range k, (p i - 1) := by
  induction k with
  | zero => simp [width]
  | succ k ih =>
    rw [sum_range_succ, ← ih, List.range_succ]
    simp [width]

theorem box_comm (b c : ℕ) (f : Signal) : box b (box c f) = box c (box b f) := by
  funext a
  unfold box
  rw [← sum_div, ← sum_div, sum_comm, div_right_comm]
  simp_rw [add_assoc]
  conv_lhs => arg 1; arg 1; arg 2; ext u; arg 2; ext v; rw [add_comm v u]

theorem smooth_perm {l m : List ℕ} (p : Periods) (h : l.Perm m) (f : Signal) :
    smooth p l f = smooth p m f := by
  induction h generalizing f with
  | nil => rfl
  | cons i _ ih => exact ih _
  | swap i j l => simp only [smooth, box_comm (p i) (p j)]
  | trans _ _ h₁ h₂ => exact (h₁ f).trans (h₂ f)

theorem box_sum (b k a : ℕ) (f : ℕ → Signal) :
    box b (fun x => ∑ i ∈ range k, f i x) a =
    ∑ i ∈ range k, box b (f i) a := by
  unfold box
  rw [sum_comm, sum_div]

theorem smooth_sum (p : Periods) (l : List ℕ) (k a : ℕ) (f : ℕ → Signal) :
    smooth p l (fun x => ∑ i ∈ range k, f i x) a =
    ∑ i ∈ range k, smooth p l (f i) a := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    have eq : box (p i) (fun x => ∑ j ∈ range k, f j x) =
        fun x => ∑ j ∈ range k, box (p i) (f j) x := funext fun x => box_sum _ _ x _
    simp only [smooth, eq]
    exact ih (fun j => box (p i) (f j))

theorem box_bound {b a : ℕ} {f : Signal} {c : ℚ} (hb : 0 < b)
    (h : ∀ t < b, f (a+t) ≤ c) :
    box b f a ≤ c ∧ (box b f a = c ↔ ∀ t < b, f (a+t) = c) := by
  have hbq : 0 < (b : ℚ) := by exact_mod_cast hb
  have he : (∑ _t ∈ range b, c) = c * (b : ℚ) := by simp [mul_comm]
  have hu : ∀ i ∈ range b, f (a+i) ≤ c := fun i hi => h i (mem_range.mp hi)
  unfold box
  rw [div_le_iff₀ hbq, div_eq_iff hbq.ne', ← he]
  exact ⟨sum_le_sum hu, by simpa using sum_eq_sum_iff_of_le hu⟩

theorem smooth_bound {p : Periods} {l : List ℕ} {a : ℕ} {f : Signal} {c : ℚ}
    (hp : ∀ i ∈ l, 0 < p i) (h : ∀ t ≤ width p l, f (a+t) ≤ c) :
    smooth p l f a ≤ c ∧ (smooth p l f a = c ↔ ∀ t ≤ width p l, f (a+t) = c) := by
  induction l generalizing f with
  | nil => simpa [smooth, width] using (show f a ≤ c from h 0 (by simp))
  | cons i l ih =>
    have hi := hp i (by simp)
    have ht : ∀ j ∈ l, 0 < p j := fun j hj => hp j (List.mem_cons_of_mem i hj)
    rw [width_cons] at h ⊢
    have hb (u : ℕ) (hu : u ≤ width p l) :
        box (p i) f (a+u) ≤ c ∧ (box (p i) f (a+u) = c ↔
          ∀ v < p i, f (a+u+v) = c) := by
      apply box_bound hi
      intro v hv
      rw [add_assoc]
      exact h _ (by omega)
    have H := ih (f := box (p i) f) ht (fun u hu => (hb u hu).1)
    refine ⟨H.1, ?_⟩
    rw [smooth, H.2]
    constructor
    · intro he t ht'
      let u := min t (width p l)
      have hu : u ≤ width p l := min_le_right _ _
      have hv : t - u < p i := by unfold u; omega
      have hh := (hb u hu).2.mp (he u hu) (t-u) hv
      rwa [show a+u+(t-u)=a+t by unfold u; omega] at hh
    · intro he u hu
      apply (hb u hu).2.mpr
      intro v hv
      rw [add_assoc]
      exact he _ (by omega)

theorem smooth_const {p : Periods} {l : List ℕ} {a : ℕ} {f : Signal} {c : ℚ}
    (hp : ∀ i ∈ l, 0 < p i) (h : ∀ t ≤ width p l, f (a+t) = c) :
    smooth p l f a = c :=
  (smooth_bound hp (fun t ht => (h t ht).le)).2.mpr h

end
end Density

