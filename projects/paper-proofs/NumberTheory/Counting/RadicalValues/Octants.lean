module

public import NumberTheory.Counting.PowerNeighbours.Gaussian
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spacing and uniqueness of the Gaussian factors in a power fibre
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset
open scoped Classical

open PowerNeighbours Zsqrtd

variable {w u z v : GaussianInt} {a b k t : ℕ}

/-- A primitive Gaussian divisor w of a+i fixes a residue class
modulo its norm via re(w) ≡ a im(w). -/
private theorem res (h : w ∣ point a) : w.norm ∣ w.re - a*w.im := by
  obtain ⟨z,hz⟩ := h
  have hg : point a * star w = (w.norm:GaussianInt)*z := by
    rw [hz,norm_eq_mul_conj]
    ring
  exact ⟨z.im,by simpa [point,sub_eq_neg_add] using congrArg Zsqrtd.im hg⟩

theorem octant_nonneg_re (hs : sector w = sector u) : 0 ≤ (w*star u).re := by
  have sign {a b : ℤ} (h : 0 ≤ a ↔ 0 ≤ b) : 0 ≤ a*b := by
    by_cases hp : 0 ≤ a
    · exact mul_nonneg hp (h.mp hp)
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  simp [sector] at hs
  rw [re_mul,re_star,im_star]
  nlinarith only [sign hs.1,sign hs.2.1]

theorem same_divisor_of_pos (hw : w ∣ point a) (hu : u ∣ point b)
    (hn : w.norm = u.norm) (hp : 0 < w.norm) (hr : 0 < (w*star u).re)
    (hd : w.norm ∣ (b:ℤ)-a) : w = u := by
  have h₁ := res hw
  have h₂ := res hu
  rw [← hn] at h₂
  have hi : w.norm ∣ (w*star u).im := by
    have h := dvd_add
      (dvd_sub (dvd_mul_of_dvd_right h₂ w.im) (dvd_mul_of_dvd_right h₁ u.im))
      (dvd_mul_of_dvd_left hd (w.im*u.im))
    convert h using 1
    rw [im_mul,im_star,re_star]
    ring
  have hh : (w*star u).re^2 + (w*star u).im^2 = w.norm^2 := by
    rw [← show (w*star u).norm = (w*star u).re^2 + (w*star u).im^2 by simp [norm,sq]; ring,
      norm_mul,norm_conj,← hn,sq]
  have hzero : (w*star u).im = 0 := by
    by_contra h
    have hd' : w.norm ∣ |(w*star u).im| := by
      rcases le_total 0 (w*star u).im with ht|ht
      · rwa [abs_of_nonneg ht]
      rwa [abs_of_nonpos ht,dvd_neg]
    have hle := Int.le_of_dvd (abs_pos.mpr h) hd'
    have hv := pow_le_pow_left₀ hp.le hle 2
    rw [sq_abs] at hv
    nlinarith only [hr,hh,hv,hp]
  have he : (w*star u).re = w.norm := by
    rw [hzero] at hh
    nlinarith
  have hne : star u ≠ 0 := by
    have : 0 < (star u).norm := by rwa [norm_conj,← hn]
    exact GaussianInt.norm_pos.mp this
  apply mul_right_cancel₀ hne
  rw [← norm_eq_mul_conj,← hn]
  ext <;> simp [hzero,he]

/-- Two such divisors of equal norm in one sector coincide once the
residue is fixed. The imaginary part of w·conj(u) must vanish. -/
theorem same_divisor (hw : w ∣ point a) (hu : u ∣ point b)
    (hn : w.norm = u.norm) (hp : 0 < w.norm) (hs : sector w = sector u)
    (hd : w.norm ∣ (b:ℤ)-a) : w = u := by
  apply same_divisor_of_pos hw hu hn hp _ hd
  have h := sector_bound hs
  have h' := octant_nonneg_re hs
  have hn' := norm_mul w (star u)
  rw [norm_conj,← hn] at hn'
  have hh : (w*star u).norm = (w*star u).re^2 + (w*star u).im^2 := by simp [norm,sq]; ring
  by_contra! he
  have hz := le_antisymm he h'
  rw [hz] at h hh
  have hi : (w*star u).im = 0 := by nlinarith only [h]
  rw [hi] at hh
  nlinarith

theorem norm_point_power {e : ℕ} (h : point a = w*z^e) :
    (a:ℤ)^2 + 1 = w.norm * z.norm^e := by
  rw [← norm_point,h,norm_mul]
  congr 1
  clear h
  induction e with
  | zero => simp
  | succ e h => rw [pow_succ,norm_mul,h,pow_succ]

/-- Keep the norm of w as a divisor of the fixed coefficient.
This also covers coefficients sharing primes with t. -/
theorem power_encoding {e : ℕ} (he₂ : 2 ≤ e) (he : a^2+1 = k*t^e) :
    ∃ w z : GaussianInt, point a = w*z^e ∧ 0 < w.norm ∧ w.norm ∣ (k:ℤ) := by
  obtain ⟨w,z,hw,d,hd⟩ := power_factor_dvd he₂ (show t^e ∣ a^2+1 by rw [he]; exact dvd_mul_left ..)
  have hn := norm_point_power hw
  have hp : 0 < w.norm := by
    by_contra! h
    rw [le_antisymm h (GaussianInt.norm_nonneg _),zero_mul] at hn
    nlinarith
  have ht : t ≠ 0 := by rintro rfl; simp [zero_pow (show e ≠ 0 by omega)] at he
  refine ⟨w,z,hw,hp,d^e,?_⟩
  apply mul_right_cancel₀ (by positivity : (t:ℤ)^e ≠ 0)
  rw [← show (a:ℤ)^2+1 = k*(t:ℤ)^e by exact_mod_cast he,hn,hd]
  rw [mul_pow]; ring

end NumberTheory.Counting.RadicalValues
