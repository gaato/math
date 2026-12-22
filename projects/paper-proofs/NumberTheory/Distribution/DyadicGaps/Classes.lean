module

public import NumberTheory.Distribution.DyadicGaps.Singular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute continuity and uniqueness of the real phase
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps
open Finset
open scoped Classical


open MeasureTheory

variable {p q : ℚ → ℝ} {u v : ℝ}

/-- One grid is contained in the other precisely when the ratio of
their units is itself a positive dyadic rational. -/
theorem atomLaw_ac_iff (hp : FullGrid p) (hq : FullGrid q)
    (hv : 0 < v) :
    atomLaw u p ≪ atomLaw v q ↔ ∃ j l : ℕ, 0 < l ∧ u/v = (l:ℝ)/2^j := by
  constructor
  · intro h
    by_contra! h'
    have h₁ : atomLaw v q {u} = 0 := by
      apply atomLaw_zero.mpr
      intro d hd he
      obtain ⟨j,l,hl,rfl⟩ := (hq d).mp hd
      change v * _ = u at he
      apply h' j l hl
      rw [← he,mul_div_cancel_left₀ _ hv.ne']
      push_cast
      rfl
    have h₂ := atomLaw_zero.mp (h h₁) _ (hp.nat one_pos)
    exact h₂ (by simp)
  rintro ⟨j,l,hl,he⟩ S hS
  apply atomLaw_zero.mpr
  intro d hd
  obtain ⟨i,n,hn,rfl⟩ := (hp d).mp hd
  have hh := atomLaw_zero.mp hS _ ((hq _).mpr
    ⟨j+i,l*n,Nat.mul_pos hl hn,rfl⟩)
  push_cast at hh ⊢
  rwa [show u*((n:ℝ)/2^i) = v*(l*n/2^(j+i)) by
    rw [(div_eq_iff hv.ne').mp he,pow_add]
    field_simp]

private theorem phase_eq (hu : 0 < u) (hv : 0 < v) (huv : u < 2*v) (hvu : v < 2*u)
    (h₁ : ∃ j l : ℕ, 0 < l ∧ u/v = (l:ℝ)/2^j)
    (h₂ : ∃ j l : ℕ, 0 < l ∧ v/u = (l:ℝ)/2^j) : u = v := by
  obtain ⟨j,l,_,he⟩ := h₁
  obtain ⟨k,n,_,he'⟩ := h₂
  have h : l*n = 2^(j+k) := by
    have h' : ((l:ℝ)/2^j)*(n/2^k) = 1 := by rw [← he,← he']; field_simp
    rw [div_mul_div_comm,div_eq_iff (by positivity),one_mul,← pow_add] at h'
    exact_mod_cast h'
  have hd : l ∣ 2^(j+k) := h ▸ dvd_mul_right l n
  obtain ⟨b,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  push_cast at he
  rw [div_eq_div_iff hv.ne' (by positivity)] at he
  rcases lt_trichotomy b j with hb|rfl|hb
  · have H := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_of_lt hb)
    rw [pow_succ] at H
    linarith only [he,mul_le_mul_of_nonneg_left H hu.le,
      mul_lt_mul_of_pos_right hvu (by positivity : (0:ℝ) < 2^b)]
  · exact mul_right_cancel₀ (show (2:ℝ)^b ≠ 0 by positivity) (he.trans (mul_comm ..))
  have H := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_of_lt hb)
  rw [pow_succ] at H
  linarith only [he,mul_le_mul_of_nonneg_right H hv.le,
    mul_lt_mul_of_pos_right huv (by positivity : (0:ℝ) < 2^j)]

/-- In one half-open dyadic band the measure class determines the phase,
even when the individual atom weights vary. -/
theorem atomLaw_equivalent_iff (hp : FullGrid p) (hq : FullGrid q)
    (hu : u ∈ Set.Ioc (1/2:ℝ) 1) (hv : v ∈ Set.Ioc (1/2:ℝ) 1) :
    (atomLaw u p ≪ atomLaw v q ∧ atomLaw v q ≪ atomLaw u p) ↔ u = v := by
  have hu' : 0 < u := by linarith [hu.1]
  have hv' : 0 < v := by linarith [hv.1]
  rw [atomLaw_ac_iff hp hq hv',atomLaw_ac_iff hq hp hu']
  constructor
  · rintro ⟨h₁,h₂⟩
    exact phase_eq hu' hv' (by linarith [hu.2,hv.1]) (by linarith [hu.1,hv.2]) h₁ h₂
  rintro rfl
  have h : ∃ j l : ℕ, 0 < l ∧ u/u = (l:ℝ)/2^j :=
    ⟨0,1,one_pos,by simp [hu'.ne']⟩
  exact ⟨h,h⟩

end NumberTheory.Distribution.DyadicGaps
