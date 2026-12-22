module

public import ArithmeticDerivative.Concentration.Windows.Spacing
public import NumberTheory.Distribution.DyadicGaps.Atomic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample sizes along windows with a fixed limiting phase

Write X/(ρ B^k) → t. In units of 2^k the window length is asymptotic
to t times the odd cofactor scale, and the sample size has a strictly
positive limit in units of that scale.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows

open Real Filter Topology Phase NumberTheory.Distribution.DyadicGaps

variable {m : ℕ} {a t : ℝ} {X k : ℕ → ℕ}

theorem phase_top (ha : topRate < a) (hk : Tendsto k atTop atTop) (ht : 0 < t)
    (h : Tendsto (fun n => (X n:ℝ)/size m a (k n)) atTop (𝓝 t)) :
    Tendsto X atTop atTop := by
  have hx := h.pos_mul_atTop ht ((size_top m ha).comp hk)
  simpa only [Function.comp_apply,div_mul_cancel₀ _ (size_pos ..).ne',
    tendsto_natCast_atTop_iff] using hx

theorem grid_length (ha : topRate < a) (hk : Tendsto k atTop atTop) (ht : 0 < t)
    (h : Tendsto (fun n => (X n:ℝ)/size m a (k n)) atTop (𝓝 t)) :
    Tendsto (fun n => (↑(X n / 2^(k n)):ℝ)/scale m a (k n)) atTop (𝓝 t) := by
  have hs := (scale_top m ha).comp hk
  have hu : Tendsto (fun n => (X n:ℝ)/2^(k n)) atTop atTop := by
    have hi := h.pos_mul_atTop ht hs
    refine hi.congr fun n => ?_
    change X n / size m a (k n) * scale m a (k n) = _
    rw [size,← div_div,div_mul_cancel₀ _ (scale_pos ..).ne']
  have hd := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hu).mul h
  rw [one_mul] at hd
  refine hd.congr' ?_
  filter_upwards [(phase_top ha hk ht h).eventually (eventually_gt_atTop 0)] with n hn
  change (⌊(X n:ℝ)/2^(k n)⌋₊:ℝ)/((X n:ℝ)/2^(k n)) * (X n/size m a (k n)) = _
  have he : ⌊(X n:ℝ)/2^(k n)⌋₊ = X n/2^(k n) := by
    rw [show (2:ℝ)^k n = ↑(2^k n : ℕ) by norm_cast]
    rw [Nat.floor_div_natCast,Nat.floor_natCast]
  rw [he,size]
  field_simp

theorem phase_ratio (ha : topRate < a) (ht : 0 < t)
    (h : Tendsto (fun n => (X n:ℝ)/size m a (k n)) atTop (𝓝 t)) :
    Tendsto (fun n => (2:ℝ)^(k n)/(X n:ℝ)^(topRate/a)) atTop
      (𝓝 ((t * unitScale m) ^ (topRate/a))⁻¹) := by
  have hu := unit_pos m
  have H := ((h.mul_const (unitScale m)).rpow_const (p := topRate/a)
    (Or.inr (div_pos topRate_pos (topRate_pos.trans ha)).le)).inv₀
      (rpow_pos_of_pos (mul_pos ht hu) _).ne'
  refine H.congr fun n => ?_
  have hb := base_pos a
  rw [size_eq,show (X n:ℝ)/(unitScale m*base a^k n)*unitScale m = X n / base a^k n
    by field_simp,div_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul
      (by positivity : 0 ≤ base a),mul_comm,Real.rpow_mul_natCast hb.le,base_theta ha,inv_div]

theorem count_phase (hm : 0 < m) (K : ℕ) (ha : topRate < a) (hk : Tendsto k atTop atTop)
    (ht : 0 < t) (h : Tendsto (fun n => (X n:ℝ)/size m a (k n)) atTop (𝓝 t)) :
    Tendsto (fun n => inverseCount m K a (X n) / scale m a (k n))
      atTop (𝓝 (countingProfile a t)) := by
  have hx := phase_top ha hk ht h
  have H := ((((inverse_asymptotic hm K ha).comp hx).mul
    (h.rpow_const (p := beta a) (Or.inr (beta_pos ha).le))).div_const
      (unitScale m ^ (topRate/a))).add ((counting_continuous ha ht).tendsto.comp h)
  rw [zero_mul,zero_div,zero_add] at H
  refine H.congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with n hn
  let y := (X n:ℝ)/size m a (k n)
  have hy : 0 < y := div_pos (by positivity) (size_pos ..)
  have he : (X n:ℝ) = y * size m a (k n) := (div_mul_cancel₀ _ (size_pos ..).ne').symm
  simp only [Function.comp_apply]
  rw [exact_ratio m K ha hy he, div_mul_cancel₀ _ (rpow_pos_of_pos hy _).ne',
    mul_div_cancel_left₀ _ (rpow_pos_of_pos (unit_pos m) _).ne',sub_add_cancel]
  have he' : limitX m a (k n) y = X n := by rw [limitX,← he,Nat.floor_natCast]
  rw [whole,he']

theorem twice_phase (h : Tendsto (fun n => (X n:ℝ)/size m a (k n)) atTop (𝓝 t)) :
    Tendsto (fun n => (↑(2*X n):ℝ)/size m a (k n)) atTop (𝓝 (2*t)) := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using h.const_mul 2

theorem profile_gain (ha : topRate < a) (ht : 0 < t) :
    0 < countingProfile a (2*t) - countingProfile a t := by
  have ht' : 0 < 2*t := by positivity
  have h₁ := (counting_supports ha).1.line ht' ht
  have h₂ := mul_pos (profile_increasing ha ht') ht
  linarith only [h₁,h₂]

theorem start_phase_eq (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (hk : Tendsto k atTop atTop) (ht : 0 < t)
    (h : Tendsto (fun n => (X n:ℝ)/size m a (k n)) atTop (𝓝 t)) :
    Tendsto (fun n =>
      ((starts (block m K a (X n))).card:ℝ)/scale m a (k n)) atTop (𝓝 (countingProfile a (2*t) - countingProfile a t)) := by
  have ht' : 0 < 2*t := by positivity
  have hs := (count_phase hm K ha hk ht' (X := fun n => 2*X n) (twice_phase h)).sub
    (count_phase hm K ha hk ht h)
  have hd := hs.sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ((scale_top m ha).comp hk))
  rw [sub_zero] at hd
  refine hd.congr' ?_
  have hx := phase_top ha hk ht h
  have hu := (concentrated hm K ha).card_top ((div_lt_one (topRate_pos.trans ha)).mpr ha)
  filter_upwards [(hu.comp hx).eventually (eventually_ge_atTop 1)] with n hn
  change (1:ℝ) ≤ (block m K a (X n)).card at hn
  have h₁ : 1 ≤ (block m K a (X n)).card := by exact_mod_cast hn
  simp only [Function.comp_apply,card_starts,Nat.cast_sub h₁,Nat.cast_one,block_card,sub_div]

theorem start_phase (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (hk : Tendsto k atTop atTop) (ht : 0 < t)
    (h : Tendsto (fun n => (X n:ℝ)/size m a (k n)) atTop (𝓝 t)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n =>
      ((starts (block m K a (X n))).card:ℝ)/scale m a (k n)) atTop (𝓝 c) :=
  ⟨_,profile_gain ha ht,start_phase_eq hm K ha hk ht h⟩

end ArithmeticDerivative.Collision.Ordinary.Windows
