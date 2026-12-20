module

public import ArithmeticDerivative.Conjectures.CollisionRates.Drops
public import ArithmeticDerivative.Conjectures.CollisionRates.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realizing rates by scaling adjacent integers

The slope of the gap must equal the signed drop. A seed fixes its residue,
and the exponent supplies the remaining slope. The resulting logarithm
is affine in the drop, giving uniform control at both endpoints.
-/

@[expose] public section
namespace ArithmeticDerivative.Collision

variable {d : ℕ → ℤ} {n T : ℕ}

/-- The same nearby value is required at both endpoints. -/
structure RateHit (d : ℕ → ℤ) (m K : ℕ) (r ε : ℝ) (n c : ℕ) : Prop where
  index : K + 1 < n
  gap : 0 < c
  multiple : m ∣ c
  divides : (c : ℤ) ∣ d (c * n)
  equal : d (c * n) = d (c * (n + 1))
  large : (K : ℤ) * ↑(c * (n + 1)) < |d (c * n)|
  left : |rate d (c * n) - r| < ε
  right : |rate d (c * (n + 1)) - r| < ε

private theorem ratio_control {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, |x - 1| < δ → |y - L| < δ →
      |x / y - 1 / L| < ε := by
  have hc : ContinuousAt (fun z : ℝ × ℝ => z.1 / z.2) (1,L) :=
    continuousAt_fst.div continuousAt_snd hL.ne'
  obtain ⟨δ, hδ, hc'⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ, hδ, fun x y hx hy => ?_⟩
  rw [← Real.dist_eq]
  exact hc' (x := (x,y)) (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hx hy)

private theorem output_control {t : ℕ} (g : GoodDrop d n T) (hl : n ≤ t) (hu : t ≤ n+1) :
    |(T : ℝ) * (((d n : ℝ) + (n : ℝ) * (dropAt d n : ℝ)) / t - (dropAt d n : ℝ))| <
      (dropAt d n : ℝ) := by
  have ht : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by have := g.index; omega)
  have hD : (0 : ℝ) < dropAt d n := by exact_mod_cast (show 0 < dropAt d n by have := g.large; omega)
  have hdn : (0 : ℝ) < d n := by exact_mod_cast g.start
  have hTn : (T : ℝ) < n := by exact_mod_cast g.index
  have hs : (T : ℝ) * d n < (n : ℝ) * dropAt d n := by exact_mod_cast g.slope
  rw [div_sub' ht.ne', ← mul_div_assoc, abs_div, abs_of_pos ht, div_lt_iff₀ ht,
    abs_lt]
  have h₁ := mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ t by exact_mod_cast hl) hD.le
  have h₂ := mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ n+1 by exact_mod_cast hu) hD.le
  have h₃ := mul_lt_mul_of_pos_right hTn hD
  constructor
  · linarith only [h₁, h₃, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) T),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hdn.le]
  · linarith only [h₁, hs, mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) T)]

private theorem log_control {t c : ℕ} {L E : ℝ} (g : GoodDrop d n T)
    (hc : 0 < c) (he : Real.log c = L * (dropAt d n : ℝ) + E)
    (hl : n ≤ t) (hu : t ≤ n+1) :
    |(T : ℝ) * (Real.log ↑(c*t) - L * (dropAt d n : ℝ))| <
      (1 + |E|) * (dropAt d n : ℝ) := by
  have ht : 1 ≤ t := by have := g.index; omega
  have ht' : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  rw [Nat.cast_mul, Real.log_mul (by positivity) ht'.ne', he,
    show L * (dropAt d n : ℝ) + E + Real.log t - L * (dropAt d n : ℝ) = E + Real.log t by ring,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg T)).trans_lt
  rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast ht)), mul_add, add_mul, one_mul]
  have hb := Real.log_le_log ht' (show (t : ℝ) ≤ ↑(n+1) by exact_mod_cast hu)
  have h₁ : (T : ℝ) * Real.log t < (dropAt d n : ℝ) :=
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg T)).trans_lt g.log
  have h₂ : (T : ℝ) ≤ (dropAt d n : ℝ) := by exact_mod_cast g.large.le
  linarith only [h₁, mul_le_mul_of_nonneg_right h₂ (abs_nonneg E)]

private theorem rel_error {x y a C δ : ℝ} (ha : 0 < a) (hT : 0 < T)
    (h : |(T : ℝ) * (x - y * a)| < C * a) (he : C < T * δ) : |x/a - y| < δ := by
  have hT' : (0 : ℝ) < T := by positivity
  rw [div_sub' ha.ne', mul_comm a y, abs_div, abs_of_pos ha, div_lt_iff₀ ha]
  apply (mul_lt_mul_iff_right₀ hT').mp
  rw [abs_mul, abs_of_pos hT'] at h
  rw [← mul_assoc]
  exact h.trans (mul_lt_mul_of_pos_right he ha)

/-- With an affine formula for the logarithm of the gap, good drops have
one common limiting rate, uniformly over both endpoints. -/
theorem rate_control {L ε : ℝ} (E : ℝ) (hL : 0 < L) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ {d : ℕ → ℤ} {n c t : ℕ}, GoodDrop d n T → 0 < c →
      Real.log c = L * (dropAt d n : ℝ) + E → n ≤ t → t ≤ n+1 →
      d (c*t) = c * (d n + n * dropAt d n) →
      |rate d (c*t) - 1/L| < ε := by
  obtain ⟨δ, hδ, hδ'⟩ := ratio_control hL hε
  obtain ⟨T, hT⟩ := exists_nat_gt ((1 + |E|) / δ)
  rw [div_lt_iff₀ hδ] at hT
  have hT' : 0 < T := by
    by_contra! hb
    rw [show T = 0 by omega, Nat.cast_zero, zero_mul] at hT
    linarith [abs_nonneg E]
  refine ⟨T, ?_⟩
  intro d n c t g hc he hl hu hd
  have ha : (0 : ℝ) < (dropAt d n : ℝ) := by
    exact_mod_cast (show 0 < dropAt d n by have := g.large; omega)
  -- Write Δ for the drop. At either endpoint c*t, divide both d(c*t)/(c*t)
  -- and log(c*t) by Δ. The two estimates put these quantities near 1 and L,
  -- respectively, so their quotient is near 1/L.
  have h₁ := output_control g hl hu
  have h₂ := log_control g hc he hl hu
  have h₃ := hδ' _ _ (rel_error (y := 1) (C := 1) ha hT' (by simpa using h₁)
    (by linarith [abs_nonneg E])) (rel_error ha hT' h₂ hT)
  rw [div_div_div_cancel_right₀ ha.ne'] at h₃
  unfold rate
  rw [hd, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, mul_div_mul_left _ _ (show (c : ℝ) ≠ 0 by positivity)]
  simpa only [Nat.cast_mul] using h₃

variable {p m w : ℕ} {z : ℤ}

/-- All sufficiently large drops in the class give integral exponents.
The logarithm of the resulting gap is affine in the drop. -/
private theorem realize (h : LeibnizZ d) (hp : 0 < p) (ha : 0 < d p)
    (hw : 0 < w) (hwz : d w = w * z) (hm : 0 < m)
    (J : ℕ) (L : ℝ) (hL : L * (d p : ℝ) = Real.log ↑(p ^ p))
    (hmod : dropAt d n % d p = z % d p)
    (hdrop : z + d p * d m + d p * J < dropAt d n) :
    ∃ j : ℕ, J < j ∧ let c := geometricGap d p w m j
      0 < c ∧ m ∣ c ∧ d c = c * dropAt d n ∧
      Real.log c = L * (dropAt d n : ℝ) +
        (Real.log ↑(w * (m ^ m) ^ (d p).toNat) - L * ((z + d p * d m : ℤ) : ℝ)) := by
  obtain ⟨j, hj, hc, hmc, hdc, he⟩ := h.integral_gap hp ha hw hwz hm J hmod hdrop
  let y := z + d p * d m
  refine ⟨j, hj, hc, hmc, hdc, ?_⟩
  have hjL : (dropAt d n : ℝ) - (y : ℝ) = (d p : ℝ) * j := by exact_mod_cast he
  change Real.log ↑(w * (m ^ m) ^ (d p).toNat * (p ^ p) ^ j) =
    L * (dropAt d n : ℝ) + (Real.log ↑(w * (m ^ m) ^ (d p).toNat) - L * (y : ℝ))
  rw [Nat.cast_mul _ ((p ^ p) ^ j), Real.log_mul (by positivity) (by positivity),
    Nat.cast_pow (p ^ p), Real.log_pow, ← hL]
  linarith only [congrArg (fun x : ℝ => L * x) hjL]

/-- Fix a seed, a divisor, and an anchor. All good drops in this class
sufficiently far out give collisions with both rates close to that anchor. -/
theorem LeibnizZ.from_seed (h : LeibnizZ d) (hp : 0 < p) (ha : 0 < d p)
    (hw : 0 < w) (hwz : d w = w * z) (hm : 0 < m) (K J : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ n : ℕ, GoodDrop d n T → dropAt d n % d p = z % d p →
      ∃ j : ℕ, J < j ∧ RateHit d m K (rate d p) ε n (geometricGap d p w m j) ∧
        0 < d (geometricGap d p w m j * n) := by
  have hp' : 1 < p := by
    by_contra! he
    rw [show p = 1 by omega, h.one] at ha
    omega
  -- Here p can be composite. Each step of the exponent adds log(p^p) to
  -- log c and d p to the slope, so L is the reciprocal of the target rate.
  let L := Real.log ↑(p ^ p) / (d p : ℝ)
  have hL : 0 < L := div_pos (Real.log_pos (by exact_mod_cast Nat.one_lt_pow hp.ne' hp'))
    (by exact_mod_cast ha)
  have hL' : L * (d p : ℝ) = Real.log ↑(p ^ p) := div_mul_cancel₀ _ (by positivity)
  have hr : rate d p = 1 / L := by
    unfold L rate
    rw [Nat.cast_pow, Real.log_pow, div_div_eq_mul_div, one_mul, div_mul_eq_div_div]
  let E := Real.log ↑(w * (m ^ m) ^ (d p).toNat) - L * ((z + d p * d m : ℤ) : ℝ)
  obtain ⟨T, hT⟩ := rate_control E hL hε
  -- Keep the output bound independent of ε. Even as the target rate
  -- approaches zero, a drop above 2*K gives |d(c*n)| > K*c*(n+1).
  obtain ⟨U, hU⟩ := exists_nat_gt (max (max (T : ℤ) (2*K + 1))
    (z + d p * d m + d p * J))
  refine ⟨U, ?_⟩
  intro n g hmod
  have hbig := g.large
  have hi := g.index
  have hn : 0 < n := by omega
  have hnpos := g.start
  obtain ⟨j, hj, hc, hmc, hdc, hlog⟩ := realize h hp ha hw hwz hm J L hL' hmod (by omega)
  obtain ⟨hprod, hprod', hlarge⟩ := h.scaled_drop (K := K) hc hn hnpos hdc (by omega)
  have gT : GoodDrop d n T := g.mono (by omega)
  refine ⟨j, hj, ⟨by omega, hc, hmc, ⟨_, hprod⟩, hprod.trans hprod'.symm,
    hlarge.trans_le (le_abs_self _), ?_, ?_⟩, lt_of_le_of_lt (by positivity) hlarge⟩
  · rw [hr]
    exact hT gT hc hlog le_rfl (by omega) hprod
  · rw [hr]
    exact hT gT hc hlog (by omega) le_rfl hprod'

/-- The seed is chosen before divisibility, precision or size is prescribed.
The progression is only asserted to work at arbitrarily late exponents. -/
theorem LeibnizZ.geometric_collisions (h : LeibnizZ d) (hp : 0 < p) (ha : 0 < d p) :
    ∃ w : ℕ, 0 < w ∧ ∀ m K J : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε →
      ∃ n j : ℕ, J < j ∧ RateHit d m K (rate d p) ε n (geometricGap d p w m j) ∧
        0 < d (geometricGap d p w m j * n) := by
  obtain ⟨w, z, hw, hwz, H⟩ := h.fixed_seed hp ha
  refine ⟨w, hw, ?_⟩
  intro m K J hm ε hε
  obtain ⟨T, hT⟩ := h.from_seed hp ha hw hwz hm K J hε
  obtain ⟨t, n, ht, gn, hn⟩ := H T
  exact ⟨n, hT n (gn.good.mono ht.le) hn⟩

end ArithmeticDerivative.Collision
