module

public import NumberTheory.Counting.RadicalValues.Octants
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact norms in the Gaussian power encoding
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open PowerNeighbours Zsqrtd

variable {a k t e : ℕ}

/-- The imaginary coordinate of a+i is one, so a common Gaussian divisor
of t and a+i has norm dividing t. -/
private theorem norm_dvd_scalar {u : GaussianInt} (hu : u ∣ point a)
    (ht : u ∣ (t : GaussianInt)) : u.norm ∣ (t : ℤ) := by
  obtain ⟨y,hy⟩ := hu
  obtain ⟨v,hv⟩ := ht
  have hc : (t : GaussianInt) = star v * star u := by
    simpa only [star_natCast,star_mul] using congrArg star hv
  have h : (t : GaussianInt) * point a = (u.norm : GaussianInt) * (star v * y) := by
    rw [hc,hy,norm_eq_mul_conj]
    ring
  exact ⟨(star v * y).im, by simpa [point] using congrArg Zsqrtd.im h⟩

/-- Split t across the two conjugate factors of the norm. Both factors
have norm dividing t and the product of their norms is t². -/
theorem power_encoding_exact (he₂ : 2 ≤ e) (he : a^2+1 = k*t^e) :
    ∃ w z : GaussianInt, point a = w*z^e ∧ w.norm = (k:ℤ) := by
  obtain ⟨w,z,hw,hd⟩ := power_factor_dvd he₂ (show t^e ∣ a^2+1 by rw [he]; exact dvd_mul_left ..)
  have ht : t ≠ 0 := by rintro rfl; simp [zero_pow (show e ≠ 0 by omega)] at he
  have hzp : z ∣ point a := by
    rw [hw]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : e ≠ 0)) _
  have hs : (t : GaussianInt) ∣ z * star z := by
    rw [← norm_eq_mul_conj]
    exact_mod_cast hd
  obtain ⟨u,v,hu,hv,heq⟩ := exists_dvd_and_dvd_of_dvd_mul hs
  have hu' := norm_dvd_scalar (hu.trans hzp) (show u ∣ (t : GaussianInt) from ⟨v,heq⟩)
  have hv' : v.norm ∣ (t : ℤ) := by
    have h₁ : star v ∣ z := by
      obtain ⟨y,hy⟩ := hv
      exact ⟨star y,by simpa [mul_comm] using congrArg star hy⟩
    have h₂ : star v ∣ (t : GaussianInt) :=
      ⟨star u,by simpa only [star_natCast,star_mul] using congrArg star heq⟩
    simpa only [norm_conj] using norm_dvd_scalar (h₁.trans hzp) h₂
  have hn : (t : ℤ) * t = u.norm * v.norm := by
    rw [← norm_mul, ← heq]
    simp [norm]
  have hnu : u.norm = (t : ℤ) := by
    have hpos : (0 : ℤ) < t := by positivity
    apply le_antisymm (Int.le_of_dvd hpos hu')
    apply le_of_mul_le_mul_right _ hpos
    rw [hn]
    exact mul_le_mul_of_nonneg_left (Int.le_of_dvd hpos hv') (GaussianInt.norm_nonneg _)
  obtain ⟨b,hb⟩ := (pow_dvd_pow_of_dvd hu e).trans (show z^e ∣ point a by rw [hw]; exact dvd_mul_left ..)
  have hh : point a = b*u^e := hb.trans (mul_comm ..)
  refine ⟨b,u,hh,?_⟩
  apply mul_right_cancel₀ (by positivity : (t:ℤ)^e ≠ 0)
  have h := norm_point_power hh
  rw [hnu] at h
  exact h.symm.trans (by exact_mod_cast he)

end NumberTheory.Counting.RadicalValues
