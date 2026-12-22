module

public import NumberTheory.Counting.RadicalValues.Octants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power spacing in a Gaussian power fibre
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset
open scoped Classical

open PowerNeighbours Zsqrtd

variable {u w z v : GaussianInt} {e a b : ℕ}

/-- Half the powers suffice. The product of two numbers within
45 degrees of the positive axis has nonnegative real part. -/
def directions (e : ℕ) (z : GaussianInt) (i : Fin (e/2)) := sector (z^(i.val+1))

private theorem cone (hs : directions e z = directions e v)
    (i : ℕ) (hi : i ≤ e/2) :
    |((z*star v)^i).im| ≤ ((z*star v)^i).re := by
  rcases i with _|j
  · simp
  have hh : sector (z^(j+1)) = sector (v^(j+1)) := congrFun hs ⟨j,hi⟩
  rw [mul_pow,← star_pow]
  have hb := sector_bound hh
  have hn := octant_nonneg_re hh
  exact (sq_le_sq.mp hb).trans (abs_of_nonneg hn).le

private theorem prefix_real (hs : ∀ i ≤ e/2, |((z*star v)^i).im| ≤ ((z*star v)^i).re) (i : ℕ) (hi : i < e) :
    0 ≤ ((z*star v)^i).re := by
  have hl := hs (i/2) (by omega)
  have hr := hs (i-i/2) (by omega)
  have h := mul_le_mul hl hr (abs_nonneg _) ((abs_nonneg _).trans hl)
  rw [← abs_mul] at h
  have eq : (z*star v)^i = (z*star v)^(i/2) * (z*star v)^(i-i/2) := by
    rw [← pow_add,show i/2+(i-i/2) = i by omega]
  rw [eq,re_mul]
  linarith only [(le_abs_self _).trans h]

private theorem im_sign (hr : ∀ i < e, 0 ≤ (u^i).re) (hu : 0 ≤ u.re)
    (j : ℕ) (hj : j ≤ e) : 0 ≤ (u^j).im * u.im := by
  induction j with
  | zero => simp
  | succ i hi =>
    rw [pow_succ,im_mul,add_mul]
    have h₁ := mul_nonneg (hr i hj) (mul_self_nonneg u.im)
    have h₂ := mul_nonneg (hi (by omega)) hu
    nlinarith only [h₁,h₂]

private theorem last_step (hu : 1 ≤ u.re) (hi : u.im ≠ 0) {y : GaussianInt}
    (hr : 0 ≤ y.re) (hs : 0 ≤ y.im * u.im) : y.norm ≤ (y*u).im^2 := by
  have hb : 1 ≤ u.im^2 := by have : 0 < u.im^2 := sq_pos_of_ne_zero hi; omega
  have ha : 1 ≤ u.re^2 := by nlinarith
  have hc := mul_nonneg hs (mul_nonneg hr (show 0 ≤ u.re by omega))
  have hx := mul_le_mul_of_nonneg_left hb (sq_nonneg y.re)
  have hy := mul_le_mul_of_nonneg_left ha (sq_nonneg y.im)
  simp only [im_mul,norm]
  nlinarith only [hc,hx,hy]

private theorem power_gap (he : 2 ≤ e) (hs : ∀ i ≤ e/2, |((z*star v)^i).im| ≤ ((z*star v)^i).re)
    (hi : ((z*star v)^e).im ≠ 0) :
    (z.norm*v.norm)^(e-1) ≤ ((z*star v)^e).im^2 := by
  let u := z*star v
  have hr (i : ℕ) (h : i < e) : 0 ≤ (u^i).re := prefix_real hs i h
  have hi' : u.im ≠ 0 := by
    intro h
    apply hi
    change (u^e).im = 0
    exact (show ∀ n : ℕ, (u^n).im = 0 by
      intro n
      induction n with
      | zero => simp
      | succ i ih => simp [pow_succ,im_mul,h,ih]) e
  have hu : 1 ≤ u.re := by
    have hb : |u.im| ≤ u.re := by simpa [u] using hs 1 (by omega)
    have := abs_pos.mpr hi'
    omega
  have hm := last_step hu hi' (hr (e-1) (by omega))
    (im_sign hr (by omega) (e-1) (by omega))
  change (z.norm*v.norm)^(e-1) ≤ (u^e).im^2
  rw [← pow_succ,Nat.sub_add_cancel (by omega)] at hm
  have hnorm (j : ℕ) : (u^j).norm = (z.norm*v.norm)^j := by
    induction j with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,norm_mul,ih,show u.norm = z.norm*v.norm by simp [u,norm_mul],pow_succ]
  rwa [hnorm] at hm

/-- Keeping both norms in the angular inequality also gives a power gap. -/
theorem cone_growth (he : 2 ≤ e) (hw : 0 < w.norm)
    (hs : ∀ i ≤ e/2, |((z*star v)^i).im| ≤ ((z*star v)^i).re) (ha : point a = w*z^e)
    (hb : point b = w*v^e) (ha₀ : 0 < a) (hlt : a < b) :
    2*a < b ∧ w.norm * (a:ℤ)^(e-1) < b := by
  have hi : (b:ℤ)-a = w.norm * ((z*star v)^e).im := by
    have hh : point a * star (point b) = (w.norm:GaussianInt) * (z*star v)^e := by
      rw [ha,hb,star_mul,star_pow,norm_eq_mul_conj,mul_pow]
      ring
    simpa [point,sub_eq_add_neg,add_comm] using congrArg Zsqrtd.im hh
  have hp : ((z*star v)^e).im ≠ 0 := by
    intro h
    rw [h,mul_zero] at hi
    omega
  have hz := norm_point_power ha
  have hv := norm_point_power hb
  have ha' : (0:ℤ) < a := by omega
  have hb' : (a:ℤ) < b := by omega
  have hprod : ((a:ℤ)*b)^2 < w.norm^2 * (z.norm*v.norm)^e := by
    rw [mul_pow, mul_pow, sq w.norm, mul_mul_mul_comm, ← hz, ← hv]
    nlinarith [sq_nonneg (a:ℤ),sq_nonneg (b:ℤ)]
  have hgap : w.norm^2 * (z.norm*v.norm)^(e-1) ≤ ((b:ℤ)-a)^2 := by
    rw [hi, mul_pow w.norm]
    exact mul_le_mul_of_nonneg_left (power_gap he hs hp) (sq_nonneg _)
  have hb₀ : 0 < (b:ℤ)-a := by omega
  have hg : w.norm * ((a:ℤ)*b)^(e-1) < ((b:ℤ)-a)^e := by
    have hsq : (w.norm * ((a:ℤ)*b)^(e-1))^2 < (((b:ℤ)-a)^e)^2 := by
      calc
        _ = w.norm^2 * (((a:ℤ)*b)^2)^(e-1) := by
          rw [mul_pow, ← pow_mul _ (e-1) 2, mul_comm (e-1) 2, pow_mul _ 2]
        _ < w.norm^2 * (w.norm^2 * (z.norm*v.norm)^e)^(e-1) :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hprod (sq_nonneg _) (by omega)) (by positivity)
        _ = (w.norm^2 * (z.norm*v.norm)^(e-1))^e := by
          rw [mul_pow _ _ (e-1), ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega),
            mul_pow (w.norm^2) _ e, ← pow_mul _ e (e-1), mul_comm e (e-1), pow_mul _ (e-1) e]
        _ ≤ _ := by
          rw [← pow_mul _ e 2, mul_comm e, pow_mul]
          exact pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (pow_nonneg
            (mul_nonneg (GaussianInt.norm_nonneg _) (GaussianInt.norm_nonneg _)) _)) hgap e
    exact lt_of_not_ge fun h => hsq.not_ge (pow_le_pow_left₀ (by positivity) h 2)
  constructor
  · have h : (a:ℤ)^e ≤ w.norm * ((a:ℤ)*b)^(e-1) := by
      calc
        _ ≤ (a:ℤ)^(2*(e-1)) := pow_le_pow_right₀ (by omega) (by omega)
        _ ≤ ((a:ℤ)*b)^(e-1) := by
          rw [pow_mul, sq]
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hb'.le ha'.le) _
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by omega)
    have h' : (a:ℤ) < (b:ℤ)-a :=
      lt_of_not_ge fun hn => (h.trans_lt hg).not_ge (pow_le_pow_left₀ hb₀.le hn e)
    omega
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ (b:ℤ)^(e-1) by positivity)
    rw [mul_assoc, ← mul_pow, ← pow_succ' (b:ℤ), Nat.sub_add_cancel (by omega)]
    exact hg.trans_le (pow_le_pow_left₀ hb₀.le (by omega) _)

theorem same_cone_input (he : 2 ≤ e) (hw : 0 < w.norm)
    (hs : ∀ i ≤ e/2, |((z*star v)^i).im| ≤ ((z*star v)^i).re) (ha : point a = w*z^e)
    (hb : point b = w*v^e) (hp : 0 < a) (hq : 0 < b)
    (hl : Nat.log 2 a = Nat.log 2 b) : a = b := by
  have gap {m n : ℕ} (hm : 0 < m) (hg : 2*m < n) : Nat.log 2 m < Nat.log 2 n := by
    refine Nat.le_log_of_pow_le (by decide) ?_
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hm.ne')).trans hg.le
  rcases lt_trichotomy a b with h|h|h
  · exact ((gap hp ((cone_growth he hw hs ha hb hp h).1)).ne hl).elim
  · exact h
  have ht : ∀ i ≤ e/2, |((v*star z)^i).im| ≤ ((v*star z)^i).re := by
    intro i hi
    rw [show (v*star z)^i = star ((z*star v)^i) by rw [star_pow, star_mul, star_star],
      im_star, re_star, abs_neg]
    exact hs i hi
  exact ((gap hq ((cone_growth he hw ht hb ha hq h).1)).ne hl.symm).elim

theorem same_power_input (he : 2 ≤ e) (hw : 0 < w.norm)
    (hs : directions e z = directions e v) (ha : point a = w*z^e)
    (hb : point b = w*v^e) (hp : 0 < a) (hq : 0 < b)
    (hl : Nat.log 2 a = Nat.log 2 b) : a = b := by
  exact same_cone_input he hw (cone hs) ha hb hp hq hl

end NumberTheory.Counting.RadicalValues
