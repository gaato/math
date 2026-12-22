module

public import NumberTheory.Counting.PowerNeighbours.Pell
public import NumberTheory.Counting.PowerNeighbours.Basic
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stripping the radical twice from a neighbour of a square
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.PowerNeighbours
open Finset
open scoped Classical

open UniqueFactorizationMonoid

variable {x q K : ℕ}

/-- Either the squarefree part is small, a large modulus with small
radical divides x, or x has a cube divisor with large base. -/
theorem layers (h : radical x < q) (hx : q^2 + 1 = x) (K : ℕ) :
    (∃ r k : ℕ, 0 < r ∧ r ≤ K ∧ 0 < k ∧ k ≤ q ∧ x = r*k^2) ∨
    (∃ m : ℕ, 0 < m ∧ m ∣ x ∧ radical m ≤ K ∧ K * radical m ≤ m) ∨
    (∃ t : ℕ, K < t ∧ t^3 ∣ x) := by
  -- Write x = (u*h)(h*B), with h the radical of x / rad(x).
  have hx' : 0 < x := by omega
  obtain ⟨e,he⟩ := (radical_dvd_self (a := x))
  have hed : e ∣ x := ⟨_,he.trans (mul_comm ..)⟩
  have ep := Nat.pos_of_dvd_of_pos hed hx'
  let h₀ := radical e
  have hp : 0 < h₀ := Nat.radical_pos e
  obtain ⟨u,hu⟩ := radical_dvd_radical hed hx'.ne'
  obtain ⟨B,hB⟩ := (radical_dvd_self (a := e))
  change radical x = h₀*u at hu
  change e = h₀*B at hB
  have ub : u < B := by
    have hl : radical x < e := by
      by_contra! hn
      nlinarith only [he,hx,h,Nat.mul_le_mul_left (radical x) hn]
    rw [hu,hB] at hl
    exact lt_of_mul_lt_mul_left hl hp.le
  have e' : x = u * B * h₀^2 := by rw [he,hu,hB]; ring
  let t := radical B
  have tp : 0 < t := Nat.radical_pos B
  have bp : 0 < B := by omega
  have up : 0 < u := Nat.pos_of_dvd_of_pos ⟨_,hu.trans (mul_comm ..)⟩ (Nat.radical_pos x)
  have td : t ∣ h₀ := radical_dvd_radical (show B ∣ e from ⟨_,hB.trans (mul_comm ..)⟩) ep.ne'
  have md : t^2*B ∣ x := by
    rw [e',mul_comm (t^2),mul_comm u,mul_assoc]
    exact mul_dvd_mul_left B ((pow_dvd_pow_of_dvd td 2).trans (dvd_mul_left ..))
  by_cases ht : K < t
  · exact Or.inr (Or.inr ⟨t,ht,by
      rw [pow_succ]
      exact (mul_dvd_mul_left _ radical_dvd_self).trans md⟩)
  by_cases hb : K ≤ B*t
  · right
    left
    have hr : radical (t^2*B) = t := by
      rw [sq,mul_assoc,radical_mul_of_dvd (dvd_mul_right ..),
        radical_mul_of_dvd (show t ∣ B from radical_dvd_self)]
    refine ⟨t^2*B,by positivity,md,by omega,?_⟩
    rw [hr]
    exact (Nat.mul_le_mul_right t hb).trans_eq (by ring)
  left
  obtain ⟨r,b,hr,hb',hbq,hs⟩ := Nat.sq_mul_squarefree_of_pos (mul_pos up bp)
  have hr' : r ≤ u*t := by
    apply Nat.le_of_dvd (by positivity)
    have hd : r ∣ u*B := ⟨_,hbq.symm.trans (mul_comm ..)⟩
    exact ((dvd_radical_iff hs.isRadical (mul_pos up bp).ne').mpr hd).trans
      (radical_mul_dvd.trans (mul_dvd_mul_right radical_dvd_self _))
  have eq : x = r*(b*h₀)^2 := by rw [e',← hbq]; ring
  have hq : 0 < q := (Nat.radical_pos x).trans h
  refine ⟨r,b*h₀,hr,hr'.trans ((Nat.mul_le_mul_right t ub.le).trans (by omega)),
    by positivity,?_,eq⟩
  by_contra! hn
  nlinarith only [hq,eq,hx,Nat.pow_le_pow_left (show q+1 ≤ b*h₀ from hn) 2,
    Nat.mul_le_mul_right ((b*h₀)^2) (show 1 ≤ r from hr)]

end NumberTheory.Counting.PowerNeighbours
