module

public import NumberTheory.Distribution.DyadicPatterns.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The direction of interactions between offsets

On a fixed grid, a large prime allows at most one signed difference
between a success test and a failure test. When that difference is
already visible, refining the grid cannot introduce a difference of
odd numerator at the new denominator.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicPatterns
open Finset Real Filter Topology PrimeArcs


variable {p u l J H h a b c d : ℕ}

/-- A pair of offsets at which the two different arguments agree
modulo p. -/
structure Cross (l u p h a b : ℕ) : Prop where
  left : a ≤ l * 2^h
  right : b ≤ l * 2^h
  eq : u*a ≡ u*b + 2^h [MOD p]

def Meets (l u p h : ℕ) := ∃ a b, Cross l u p h a b

theorem scaled (ha : a ≤ l * 2^h) (hj : h ≤ H) : 2^(H-h)*a ≤ l * 2^H := by
  have e : l * 2^H = 2^(H-h) * (l * 2^h) := by
    rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hj]
  rw [e]
  exact Nat.mul_le_mul_left _ ha

theorem Cross.lift (hx : Cross l u p h a b) (hj : h ≤ H) :
    Cross l u p H (2^(H-h)*a) (2^(H-h)*b) := by
  refine ⟨scaled hx.left hj,scaled hx.right hj,?_⟩
  have e := hx.eq.mul_left (2^(H-h))
  rwa [mul_add,← pow_add,Nat.sub_add_cancel hj,mul_left_comm _ u,
    mul_left_comm (2^(H-h)) u b] at e

theorem Cross.unique (hx : Cross l u p h a b) (hy : Cross l u p h c d)
    (hp : 2*(l*2^h) < p) (hu : p.Coprime u) : a + d = c + b := by
  have e : u*(a+d) ≡ u*(c+b) [MOD p] := by
    rw [mul_add,mul_add]
    exact (hx.eq.add_right _).trans (by
      rw [add_right_comm,add_comm (u*b),← add_right_comm]
      exact (hy.eq.add_right _).symm)
  have := hx.left
  have := hx.right
  have := hy.left
  have := hy.right
  exact (e.cancel_left_of_coprime hu).eq_of_lt_of_lt (by omega) (by omega)

theorem Cross.ne (hx : Cross l u p h a b) (hp : p.Coprime 2) (hp' : 1 < p) :
    a ≠ b := by
  rintro rfl
  have hd : p ∣ 2^h := Nat.modEq_zero_iff_dvd.mp
    ((hx.eq.symm.add_left_cancel' (u*a)) : 2^h ≡ 0 [MOD p])
  exact hp'.ne' ((hp.pow_right h).eq_one_of_dvd hd)

theorem Cross.no_fine (hx : Cross l u p h a b) (hm : Meets l u p J)
    (hj : J < h) (hp : 2*(l*2^h) < p) (hu : p.Coprime u)
    (hd : 2 ∣ b) : 2 ∣ a := by
  obtain ⟨c,d,hy⟩ := hm
  have he := hx.unique (hy.lift hj.le) hp hu
  have hh : 2 ∣ 2^(h-J) := dvd_pow_self _ (by omega : h-J ≠ 0)
  exact (Nat.dvd_add_iff_left (hh.mul_right d)).mpr
    (he.symm ▸ dvd_add (hh.mul_right c) hd)

/-- All possible interferences on the coarse grid point in the
same direction. No interior offset of higher depth is reached. -/
structure Directed (l u p J H : ℕ) (forward : Bool) : Prop where
  order : ∀ {a b}, Cross l u p J a b → (if forward then b < a else a < b)
  fine : ∀ {h a b}, J < h → h ≤ H → Cross l u p h a b → 2 ∣ b → 2 ∣ a

theorem directed_empty (hj : J ≤ H) (hm : ¬ Meets l u p H) (f : Bool) :
    Directed l u p J H f := by
  constructor
  · exact fun {a b} h => (hm ⟨_,_,h.lift hj⟩).elim
  exact fun {_ _ _} _ hh h => (hm ⟨_,_,h.lift hh⟩).elim

theorem directed_hit (hj : J ≤ H) (hp : 2*(l*2^H) < p) (hu : p.Coprime u)
    (hp₂ : p.Coprime 2) (hp' : 1 < p) (hm : Meets l u p J) :
    ∃ f : Bool, Directed l u p J H f := by
  have hp₁ (h) (hh : h ≤ H) : 2*(l*2^h) < p := by
    apply lt_of_le_of_lt _ hp
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hh))
  obtain ⟨a,b,hs⟩ := hm
  refine ⟨decide (b < a),?_,?_⟩
  · intro i j hx
    have := hs.unique hx (hp₁ _ hj) hu
    have := hs.ne hp₂ hp'
    split <;> simp_all only [decide_eq_true_eq,not_lt] <;> omega
  exact fun {h i j} hh hh' he => he.no_fine ⟨a,b,hs⟩ hh (hp₁ h hh') hu

end NumberTheory.Distribution.DyadicPatterns
