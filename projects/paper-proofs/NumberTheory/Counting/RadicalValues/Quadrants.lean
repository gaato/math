module

public import NumberTheory.Counting.RadicalValues.Octants
import Mathlib.Tactic.Linarith

/-! # A half-open quadrant distinguishes the four Gaussian associates. -/

@[expose] public section
namespace NumberTheory.Counting.RadicalValues
open Zsqrtd

def quadrant (w : GaussianInt) : Bool × Bool :=
  (decide (0 < w.re ∨ w.re = 0 ∧ 0 < w.im), decide (0 < w.im ∨ w.im = 0 ∧ w.re < 0))

private theorem coord {x y a b : ℤ}
    (h : (0 < x ∨ x = 0 ∧ 0 < y) ↔ (0 < a ∨ a = 0 ∧ 0 < b)) : 0 ≤ x*a := by
  by_cases hx : 0 < x
  · exact mul_nonneg hx.le (by omega)
  by_cases ha : 0 < a
  · rw [show x = 0 by omega,zero_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem quadrant_pos {w u : GaussianInt} (hp : 0 < w.norm) (hq : 0 < u.norm)
    (hs : quadrant w = quadrant u) : 0 < (w*star u).re := by
  simp only [quadrant, Prod.mk.injEq, decide_eq_decide] at hs
  have h := coord hs.1
  have g := coord (x := w.im) (a := u.im) (y := -w.re) (b := -u.re) (by simpa using hs.2)
  have hw : w.re ≠ 0 ∨ w.im ≠ 0 := by
    by_contra! hh
    simp [norm,hh] at hp
  have hu : u.re ≠ 0 ∨ u.im ≠ 0 := by
    by_contra! hh
    simp [norm,hh] at hq
  rw [re_mul,re_star,im_star]
  by_contra! hn
  have h₁ := mul_eq_zero.mp (show w.re*u.re = 0 by linarith)
  have h₂ := mul_eq_zero.mp (show w.im*u.im = 0 by linarith)
  omega

end NumberTheory.Counting.RadicalValues
