module

public import ArithmeticDerivative.RationalDynamics.Slopes
public import ArithmeticDerivative.Conjectures.UnitPreimages.Constants

/-!
# Terminating rational orbits

The last nonzero state is a constant and separates off uniquely. The
remaining factor runs through the successive inverse levels at one.
-/

@[expose] public section
namespace ArithmeticDerivative.RationalDynamics

open Function UnitPreimages

variable {x c : ℚ} {j : ℕ}

/-- The terminal slope occurs exactly one step before zero. -/
theorem zero_step_iff (x : ℚ) : Dq x = 0 ↔ Lq x = 0 := by
  rw [Dq,mul_eq_zero]
  exact or_iff_right_of_imp (fun h => h.symm ▸ Lq_zero)

theorem zero_iff : Dq^[j+1] x = 0 ↔ slopeStep^[j] (Lq x) = 0 := by
  rw [iterate_succ_apply', zero_step_iff,rational_slope_iterate]

/-- In particular termination depends only on the initial slope. -/
theorem terminates_iff :
    (∃ i, Dq^[i] x = 0) ↔ ∃ i, slopeStep^[i] (Lq x) = 0 := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,by rw [← rational_slope_iterate,hi,Lq_zero]⟩
  rintro ⟨i,hi⟩
  exact ⟨i+1,zero_iff.mpr hi⟩

theorem scale (hc : Dq c = 0) (x : ℚ) (i : ℕ) :
    Dq^[i] (c*x) = c * Dq^[i] x :=
  ((show Function.Commute (c * ·) Dq from fun y => (constant_mul hc y).symm).iterate_right i x).symm

theorem scale_period (hc : Dq c = 0) (h : c ≠ 0) (x : ℚ) :
    minimalPeriod Dq (c*x) = minimalPeriod Dq x := by
  have he (i : ℕ) : IsPeriodicPt Dq i (c*x) ↔ IsPeriodicPt Dq i x := by
    rw [IsPeriodicPt,IsPeriodicPt,IsFixedPt,IsFixedPt,scale hc,mul_right_inj' h]
  exact Nat.dvd_antisymm ((he _).mpr (isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd
    ((he _).mp (isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd

/-- A canonical normalization by the last nonzero state. -/
theorem last_iff :
    Dq^[j] x ≠ 0 ∧ Dq^[j+1] x = 0 ↔
      ∃ c y : ℚ, c ≠ 0 ∧ Dq c = 0 ∧ Dq^[j] y = 1 ∧ x = c*y := by
  constructor
  · rintro ⟨h,h'⟩
    rw [iterate_succ_apply'] at h'
    have he : x = Dq^[j] x * (x/Dq^[j] x) := (mul_div_cancel₀ x h).symm
    exact ⟨_,_,h,h',mul_left_cancel₀ h (by
      rw [mul_one,← scale h',← he]),he⟩
  rintro ⟨c,y,h,h',he,rfl⟩
  rw [iterate_succ_apply',scale h',he,mul_one]
  exact ⟨h,h'⟩

theorem normalized_unique {y : ℚ} (hc : c ≠ 0) (hc' : Dq c = 0)
    (hy : Dq^[j] y = 1) (h : x = c*y) :
    c = Dq^[j] x ∧ y = x / c := by
  rw [h,scale hc',hy,mul_one,mul_div_cancel_left₀ _ hc]
  exact ⟨rfl,rfl⟩

/-- All nonzero terminating rationals are obtained from the inverse tree
at one by constant multiplication. -/
theorem inverse_iff (hx : x ≠ 0) :
    (∃ i, Dq^[i] x = 0) ↔ ∃ c y : ℚ, c ≠ 0 ∧ Dq c = 0 ∧ (∃ j, Dq^[j] y = 1) ∧ x = c*y := by
  constructor
  · rintro h
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero
      (show Nat.find h ≠ 0 from fun e => hx (by simpa [e] using Nat.find_spec h))
    have h₀ : Dq^[j] x ≠ 0 := Nat.find_min h (by omega)
    obtain ⟨c,y,hc,hd,hy,he⟩ := last_iff.mp ⟨h₀,by simpa only [hj] using Nat.find_spec h⟩
    exact ⟨c,y,hc,hd,⟨j,hy⟩,he⟩
  rintro ⟨c,y,hc,hd,⟨j,hj⟩,he⟩
  exact ⟨j+1,(last_iff.mpr ⟨c,y,hc,hd,hj,he⟩).2⟩

end ArithmeticDerivative.RationalDynamics
