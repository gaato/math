module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubes in the Gaussian factor of a square plus one
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.PowerNeighbours
open Finset
open scoped Classical

open Zsqrtd

variable {t q : ℕ}

def point (q : ℕ) : GaussianInt := ⟨q,1⟩

theorem norm_point (q : ℕ) : (point q).norm = (q:ℤ)^2 + 1 := by
  simp [point,norm,sq]

private theorem odd_base (ht : t^3 ∣ q^2+1) : Odd t := by
  by_contra h
  obtain ⟨u,hu⟩ := Nat.not_odd_iff_even.mp h
  have hd : 4 ∣ q^2+1 := dvd_trans (show 4 ∣ t^3 by
    rw [hu]
    exact ⟨2*u^3,by ring⟩) ht
  obtain ⟨v,hv⟩ := hd
  rcases Nat.even_or_odd q with ⟨w,hw⟩|⟨w,hw⟩ <;> rw [hw] at hv <;>
    ring_nf at hv <;> omega

private theorem coprime_conj {a : GaussianInt} (h : Odd t)
    (ha : a ∣ (t:GaussianInt)) (hq : a ∣ point q) :
    IsRelPrime a (star (point q)) := by
  intro d hd hd'
  have ht := hd.trans ha
  have hi := dvd_sub (hd.trans hq) hd'
  have hd2 : d ∣ (2:GaussianInt) := by
    have he : (point q - star (point q)) * (⟨0,-1⟩ : GaussianInt) = 2 := by
      ext <;> simp [point]
    exact he ▸ dvd_mul_of_dvd_left hi _
  obtain ⟨u,hu⟩ := h
  rw [hu,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at ht
  apply isUnit_of_dvd_one
  simpa using dvd_sub ht (dvd_mul_of_dvd_left hd2 (u:GaussianInt))

private theorem conj_dvd {z w : GaussianInt} (hz : z ∣ w) : star z ∣ star w := by
  obtain ⟨a,rfl⟩ := hz
  exact ⟨star a,by rw [star_mul,mul_comm]⟩

/-- A cube divisor of q²+1 yields a Gaussian cube dividing q+i.
Its base has norm at least t. The inequality suffices for counting. -/
theorem cube_factor (ht : t^3 ∣ q^2+1) :
    ∃ w z : GaussianInt, point q = w*z^3 ∧ (t:ℤ) ≤ z.norm := by
  have hp : (t:GaussianInt)^3 ∣ point q * star (point q) := by
    rw [← norm_eq_mul_conj,norm_point]
    exact_mod_cast ht
  obtain ⟨z,h,hz,hh,he⟩ := exists_dvd_and_dvd_of_dvd_mul
    ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans hp)
  have hz' : z ∣ (t:GaussianInt) := ⟨h,he⟩
  have hh' : h ∣ (t:GaussianInt) := ⟨z,he.trans (mul_comm ..)⟩
  have h₁ := coprime_conj (odd_base ht) hz' hz
  obtain ⟨w,hw⟩ := h₁.pow_left.dvd_of_dvd_mul_right ((pow_dvd_pow_of_dvd hz' 3).trans hp)
  refine ⟨w,z,hw.trans (mul_comm ..),?_⟩
  have hc : star h ∣ (t:GaussianInt) := by simpa using conj_dvd hh'
  have hd : star h ∣ point q := by simpa using conj_dvd hh
  have hg : star h ∣ z :=
    ((coprime_conj (odd_base ht) hc hd).of_dvd_right hh).dvd_of_dvd_mul_right (he ▸ hc)
  have hd' : h ∣ star z := by simpa using conj_dvd hg
  have hn : (t:GaussianInt) ∣ (z.norm:GaussianInt) := by
    rw [he,norm_eq_mul_conj]
    exact mul_dvd_mul_left z hd'
  have hn' : (t:ℤ) ∣ z.norm := by
    obtain ⟨d,h⟩ := hn
    exact ⟨d.re,by simpa using congrArg Zsqrtd.re h⟩
  have hnz : z ≠ 0 := by
    intro hez
    have hzero := congrArg Zsqrtd.im hw
    simp [hez,point] at hzero
  exact Int.le_of_dvd (GaussianInt.norm_pos.mpr hnz) hn'


/-- Eight sectors, delimited by the axes and diagonals. -/
def sector (z : GaussianInt) : Bool × Bool × Bool :=
  (decide (0 ≤ z.re),decide (0 ≤ z.im),decide (z.im^2 ≤ z.re^2))

private theorem sector_bound {z w : GaussianInt} (h : sector z = sector w) :
    (z * star w).im^2 ≤ (z * star w).re^2 := by
  have sign {a b : ℤ} (h : 0 ≤ a ↔ 0 ≤ b) : 0 ≤ a*b := by
    by_cases hp : 0 ≤ a
    · exact mul_nonneg hp (h.mp hp)
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  simp [sector] at h
  obtain ⟨hx,hy,ha⟩ := h
  have hp : 0 ≤ (z.re^2-z.im^2) * (w.re^2-w.im^2) :=
    sign (by simpa only [sub_nonneg] using ha)
  have ht := mul_nonneg (sign hx) (sign hy)
  rw [im_mul,re_mul,im_star,re_star]
  nlinarith only [hp,ht]

private theorem cube_imaginary {z : GaussianInt} (h : z.im^2 ≤ z.re^2) :
    (z^3).im = 0 ∨ z.norm ≤ |(z^3).im| := by
  have he : (z^3).im = z.im*(3*z.re^2-z.im^2) := by
    simp [pow_succ]
    ring
  rw [he]
  by_cases hh : z.im = 0
  · simp [hh]
  right
  have hl : 1 ≤ |z.im| := by have := abs_pos.mpr hh; omega
  have hn : z.norm ≤ 3*z.re^2-z.im^2 := by
    simp [norm]
    nlinarith
  rw [abs_mul]
  exact hn.trans ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hl))

/-- With w fixed, two cubes in the same sector cannot give distinct
points on the line of imaginary part one when both norms exceed K
and both real parts are at most K². -/
theorem sector_unique {K a b : ℕ} {w z v : GaussianInt}
    (ha : a ≤ K^2) (hb : b ≤ K^2) (hw : 0 < w.norm)
    (hz : (K:ℤ) < z.norm) (hv : (K:ℤ) < v.norm) (hs : sector z = sector v)
    (he : point a = w*z^3) (hf : point b = w*v^3) : a = b := by
  have hi : (b:ℤ)-a = w.norm * ((z*star v)^3).im := by
    have hh : point a * star (point b) = (w.norm:GaussianInt) * (z*star v)^3 := by
      rw [he,hf,star_mul,star_pow,norm_eq_mul_conj]
      ring
    have hi := congrArg Zsqrtd.im hh
    simpa [point,sub_eq_add_neg,add_comm] using hi
  rcases cube_imaginary (sector_bound hs) with hh|hl
  · rw [hh,mul_zero] at hi
    omega
  have hr : (↑(K^2 : ℕ):ℤ) < (z * star v).norm := by
    rw [norm_mul,norm_conj,Nat.cast_pow,sq]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hz.le hv (by positivity) (by omega)
  have he' : (↑(K^2 : ℕ):ℤ) < |(b:ℤ)-a| := by
    rw [hi,abs_mul,abs_of_pos hw]
    exact (hr.trans_le hl).trans_le (le_mul_of_one_le_left (abs_nonneg _) (by omega))
  exact (he'.not_ge (abs_le.mpr ⟨by omega,by omega⟩)).elim

end NumberTheory.Counting.PowerNeighbours
