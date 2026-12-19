module

public import ArithmeticDerivative.Concentration.Phase.Scale
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximating the log cutoff by an odd periodic function

For fixed R, multiplication by 2^k permutes the odd-prime residue
classes. The tail estimate for progressions is uniform enough to let
the step grow exponentially with k.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real Filter Topology NumberTheory.Correlations
open NumberTheory.PrimeSeries Concentration Summatory

variable {R u k m : ℕ} {a t ε : ℝ}

def period (R : ℕ) := outside {2} R
theorem period_pos (R : ℕ) : 0 < period R := outside_pos _ _
theorem period_odd (R : ℕ) : (period R).Coprime 2 :=
  outside_coprime Nat.prime_two (mem_singleton_self _) R

def oddPart (R n : ℕ) :=
  ∑ z ∈ powers R with p z.1 ≠ 2, mass z * NumberTheory.Distribution.bit (modulus z ∣ n)

def residueScore (a : ℝ) (R r : ℕ) := score a (oddPart R r) (oddPart R (r+1))

def approx (a : ℝ) (R k u : ℕ) := score a (trunc R u) (trunc R (2^k*u+1))

def level (m : ℕ) (a : ℝ) (k u : ℕ) :=
  score a (L u) (L (2^k*u+1)) + error m a (2^k*u)

theorem oddPart_periodic {i j : ℕ} (he : i ≡ j [MOD period R]) :
    oddPart R i = oddPart R j := by
  refine sum_congr rfl fun z hz => ?_
  have hd : modulus z ∣ period R := dvd_prod_of_mem modulus (by simpa using hz :
    z ∈ (powers R).filter (fun z => p z.1 ∉ ({2} : Finset ℕ)))
  rw [he.dvd_iff hd]

theorem oddPart_odd (R : ℕ) (hu : ¬2 ∣ u) : oddPart R u = trunc R u := by
  apply sum_filter_of_ne
  intro z hz hne he
  have hn : ¬modulus z ∣ u := fun h => hu
    (he ▸ ((dvd_pow_self _ (mem_powers.mp hz).1.ne').trans h : p z.1 ∣ u))
  exact hne (by rw [NumberTheory.Distribution.bit_no hn,mul_zero])

theorem oddPart_mul (R k u : ℕ) : oddPart R (2^k*u) = oddPart R u := by
  refine sum_congr rfl fun z hz => ?_
  have hc := (Nat.coprime_primes (prime z.1) Nat.prime_two).mpr (mem_filter.mp hz).2
  simp only [modulus,(hc.pow z.2 k).dvd_mul_left]

theorem approx_eq (a : ℝ) (R : ℕ) (hk : 0 < k) (hu : ¬2 ∣ u) :
    approx a R k u = residueScore a R (2^k*u % period R) := by
  have he := Nat.mod_modEq (2^k*u) (period R)
  have h₂ : 2 ∣ 2^k*u := dvd_mul_of_dvd_left (dvd_pow_self 2 hk.ne') _
  rw [approx,residueScore,oddPart_periodic he,oddPart_periodic (he.add_right 1),
    oddPart_mul,oddPart_odd R hu,oddPart_odd R (by omega : ¬2 ∣ 2^k*u+1)]

theorem cut_le (m k : ℕ) (a : ℝ) (ht : 0 < t) :
    (cut m a k t:ℝ) ≤ t * scale m a k :=
  Nat.floor_le (mul_pos ht (scale_pos ..)).le

theorem cut_top (m : ℕ) (ha : topRate < a) (ht : 0 < t) :
    Tendsto (fun k => cut m a k t) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((scale_top m ha).const_mul_atTop ht)

private theorem linear_small (m : ℕ) (ha : topRate < a) (x y : ℝ) :
    Tendsto (fun k : ℕ => (x*k+y)/scale m a k) atTop (𝓝 0) := by
  have hu := tendsto_pow_const_div_const_pow_of_one_lt 1 (step_gt ha)
  simp only [pow_one] at hu
  have hv := (hu.const_mul x).div_const (unitScale m)
  have hh := (tendsto_const_nhds (x := y)).div_atTop (scale_top m ha)
  have he (k : ℕ) : (x*k+y)/scale m a k =
      x * ((k:ℝ) / step a ^ k) / unitScale m + y/scale m a k := by
    unfold scale
    ring
  simp_rw [he]
  simpa using hv.add hh

private theorem small_cost (m : ℕ) (ha : topRate < a) (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      log ↑(2^k * cut m a k t + 1) * logCost ≤ ε * scale m a k := by
  let x := (log 2 + (gamma a - 1)*log 2) * logCost
  let y := (log t - logPenalty m + log 2) * logCost
  filter_upwards [(linear_small m ha x y).eventually (gt_mem_nhds he),
    (cut_top m ha ht).eventually (eventually_gt_atTop 0)] with k h hi
  rw [div_lt_iff₀ (scale_pos ..)] at h
  refine le_trans ?_ h.le
  have h₀ := log_successor_le (Nat.mul_pos (by positivity : 0 < 2^k) hi)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_pow,Nat.cast_ofNat,log_pow] at h₀
  have h₁ := log_le_log (by positivity) (cut_le m k a ht)
  rw [log_mul ht.ne' (scale_pos ..).ne',log_scale] at h₁
  unfold x y
  linarith only [mul_le_mul_of_nonneg_right h₀ logCost_nonneg,
    mul_le_mul_of_nonneg_right h₁ logCost_nonneg]

/-- R is chosen first. The approximation then works at every
sufficiently late layer, despite the varying residue class. -/
theorem level_tail (m : ℕ) (ha : topRate < a) (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      (∑ u ∈ Ioc 0 (cut m a k t), |level m a k u - approx a R k u|) ≤ ε * scale m a k := by
  have hg := gamma_gt ha
  let c := log 4 * gamma a
  have hc : 0 < c := mul_pos log_four_pos (zero_lt_one.trans hg)
  let δ := ε / (c*t + c*(t+1) + t)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : (c*t + c*(t+1) + t)*δ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((error_zero m a).eventually
    (Metric.ball_mem_nhds _ hd))
  filter_upwards [tail_total hd,marginal_tail hd] with R h₁ h₂
  filter_upwards [small_cost m ha ht hd,eventually_ge_atTop (max N R)] with k h₃ hk
  let M := cut m a k t
  let Y := 2^k*M+1
  have hpow : N ≤ 2^k := (le_max_left _ R).trans (hk.trans Nat.lt_two_pow_self.le)
  have hM : (M:ℝ) ≤ t*scale m a k := cut_le m k a ht
  have hR : R ≤ Y ∨ M = 0 := by
    by_cases h : M = 0
    · exact Or.inr h
    exact Or.inl ((le_max_right N R).trans (hk.trans (Nat.lt_two_pow_self.le.trans
      ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)).trans (Nat.le_succ _)))))
  rcases hR with hR|hR
  case inr =>
    change (∑ u ∈ Ioc 0 M, _) ≤ _
    simp [hR, mul_nonneg he.le (scale_pos m a k).le]
  have hv := progression_tail (Nat.succ_pos (2^k*M)) hR (Nat.coprime_one_right (2^k))
    one_pos (le_refl Y)
  have hw := (h₂ Y hR).le
  have hi (u : ℕ) (hu : u ∈ Ioc 0 M) :
      |level m a k u - approx a R k u| ≤
        c * |(L u:ℝ) - trunc R u| + c * ((L (2^k*u+1):ℝ) - trunc R (2^k*u+1)) + δ := by
    have hnu := (mem_Ioc.mp hu).1
    have herr := hN (2^k*u) (hpow.trans (Nat.le_mul_of_pos_right _ hnu))
    rw [Real.dist_eq,sub_zero,abs_lt] at herr
    have ht₁ := mul_nonneg hc.le (tail_nonneg R hnu)
    have ht₂ := mul_nonneg (mul_pos log_four_pos (sub_pos.mpr hg)).le
      (tail_nonneg R (Nat.succ_pos (2^k*u)))
    have ht₃ := mul_nonneg log_four_pos.le (tail_nonneg R (Nat.succ_pos (2^k*u)))
    rw [abs_of_nonneg (tail_nonneg R hnu),abs_le]
    unfold level approx score c
    unfold c at ht₁
    constructor <;> linarith only [herr,ht₁,ht₂,ht₃]
  apply (sum_le_sum hi).trans
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,Nat.card_Ioc,Nat.sub_zero,
    nsmul_eq_mul]
  change log ↑Y * logCost ≤ _ at h₃
  have h₄ := mul_le_mul_of_nonneg_right hM hd.le
  have h₅ := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg M)
  linarith only [mul_le_mul_of_nonneg_left (h₁ M) hc.le,
    mul_le_mul_of_nonneg_left hv hc.le,mul_le_mul_of_nonneg_left h₅ hc.le,
    mul_le_mul_of_nonneg_left h₃ hc.le, h₄, mul_le_mul_of_nonneg_left h₄ hc.le,
    congrArg (fun z => z * scale m a k) hδ]

end ArithmeticDerivative.Collision.Ordinary.Phase
