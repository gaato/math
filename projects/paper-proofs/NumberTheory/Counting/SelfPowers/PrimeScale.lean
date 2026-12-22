module

public import NumberTheory.PrimePairs.Counts
public import NumberTheory.PrimeSeries.Majorant
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting scale for prime self-powers

Write L = log N and M = log L. At a cutoff x = t L/M both
π(x)/(L/M²) and x log x/L approach t. Thus prime indices and log
self-powers are measured in matching units.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.SelfPowers

open Real Filter Topology Finset PrimeSeries PrimePairs

def size (N : ℕ) := log N / (log (log N))^2

def cutoff (N : ℕ) := log N / log (log N)

def cost (N i : ℕ) := (p i:ℝ) * log (p i) / log N

theorem cost_nonneg (N i : ℕ) : 0 ≤ cost N i :=
  div_nonneg (mul_nonneg (p_pos i).le (lp_pos i).le) (log_natCast_nonneg _)

theorem log_top : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem log_quotient (j : ℕ) :
    Tendsto (fun N : ℕ => log N / (log (log N))^j) atTop atTop := by
  have h : Tendsto (fun N : ℕ => log (log N) ^ j / log N) atTop (𝓝[>] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero.comp log_top),?_⟩
    filter_upwards [log_top.eventually (eventually_gt_atTop 1)] with N hn
    exact div_pos (pow_pos (log_pos hn) j) (zero_lt_one.trans hn)
  simpa only [Pi.inv_def,inv_div] using h.inv_tendsto_nhdsGT_zero

theorem size_top : Tendsto size atTop atTop := log_quotient 2

theorem cutoff_top : Tendsto cutoff atTop atTop := by
  unfold cutoff
  simpa only [pow_one] using log_quotient 1

private theorem log_cutoff :
    Tendsto (fun N => log (cutoff N) / log (log N)) atTop (𝓝 1) := by
  have h := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_log_atTop.comp log_top))
    |>.const_sub 1
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [log_top.eventually (eventually_gt_atTop 1)] with N hn
  have hp := log_pos hn
  rw [cutoff,log_div (zero_lt_one.trans hn).ne' hp.ne',sub_div,div_self hp.ne']
  rfl

theorem price_at {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => t*cutoff N * log (t*cutoff N) / log N) atTop (𝓝 t) := by
  have h := (((tendsto_const_nhds (x := log t)).div_atTop
    (tendsto_log_atTop.comp log_top)).add log_cutoff).const_mul t
  rw [zero_add,mul_one] at h
  apply h.congr'
  filter_upwards [log_top.eventually (eventually_gt_atTop 1)] with N hn
  have hl := zero_lt_one.trans hn
  have hm := log_pos hn
  simp only [Function.comp_apply,cutoff]
  rw [log_mul ht.ne' (div_pos hl hm).ne']
  field_simp

theorem rank_at {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => ((primes 1 1 (t * cutoff N)).card:ℝ) / size N)
      atTop (𝓝 t) := by
  have h := ((primeCount_limit (m := 1) (a := 1) one_pos (by decide) ht.le).comp cutoff_top).div
    log_cutoff one_ne_zero
  simp only [Nat.totient_one,Nat.cast_one,div_one] at h
  apply h.congr'
  filter_upwards [log_top.eventually (eventually_gt_atTop 1),
    cutoff_top.eventually (eventually_gt_atTop 1)] with N hn hc
  have hl := zero_lt_one.trans hn
  have hm := log_pos hn
  have hx := log_pos hc
  simp only [Pi.div_apply,Function.comp_apply,primeCount,scale,size]
  unfold cutoff at hx ⊢
  field_simp

theorem index_iff {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    (p i:ℝ) ≤ x ↔ i < (primes 1 1 x).card := by
  have he : primes 1 1 x = (range (⌊x⌋₊+1)).filter Nat.Prime := by
    ext q
    rw [mem_primes hx,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hx]
    simp [Nat.ModEq,Nat.mod_one,and_comm]
  rw [he,← Nat.count_eq_card_filter_range,← not_le,
    Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime,not_le,Nat.lt_succ_iff,Nat.le_floor_iff hx]
  rfl


private theorem at_threshold {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (b : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ,
      ((i:ℝ)/size N ≤ t-r → cost N (i+b) ≤ t+r) ∧
      (cost N (i+b) ≤ t-r → (i:ℝ)/size N ≤ t+r) := by
  have hu := (rank_at ht).sub ((tendsto_const_nhds (x := (b:ℝ))).div_atTop size_top)
  rw [sub_zero] at hu
  filter_upwards [Metric.tendsto_nhds.mp hu r hr,Metric.tendsto_nhds.mp (price_at ht) r hr,
    (cutoff_top.const_mul_atTop ht).eventually (eventually_gt_atTop 1),
    size_top.eventually (eventually_gt_atTop 0)] with N h₁ h₂ hx hs i
  rw [Real.dist_eq,abs_lt] at h₁ h₂
  have hp := p_pos (i+b)
  have hy := zero_lt_one.trans hx
  have hv := index_iff hy.le (i+b)
  have he : (p (i+b):ℝ) ≤ t * cutoff N ↔
      (i:ℝ)/size N < (↑(primes 1 1 (t*cutoff N)).card:ℝ)/size N - b/size N := by
    rw [hv,lt_sub_iff_add_lt,← add_div,div_lt_div_iff_of_pos_right hs]
    exact_mod_cast Iff.rfl
  constructor
  · intro h
    have hx' := he.mpr (by linarith only [h,h₁.1])
    exact (div_le_div_of_nonneg_right (mul_le_mul hx' (log_le_log hp hx')
      (lp_pos (i+b)).le hy.le) (log_natCast_nonneg N)).trans (by linarith only [h₂.2])
  intro h
  have hx' : (p (i+b):ℝ) ≤ t * cutoff N := by
    by_contra! hn
    have hh : t * cutoff N * log (t * cutoff N) / log N ≤ cost N (i+b) :=
      div_le_div_of_nonneg_right (mul_le_mul hn.le (log_le_log hy hn.le)
        (log_pos hx).le hp.le) (log_natCast_nonneg N)
    linarith only [hh,h,h₂.1]
  linarith only [he.mp hx',h₁.2]

private theorem grid {v r : ℝ} (hr : 0 < r) (hv : 0 ≤ v) (hu : v ≤ 1) :
    ∃ j ∈ range (⌊1/r⌋₊+2), v ≤ (j+1:ℝ)*r-r ∧ (j+1:ℝ)*r+r ≤ v+3*r := by
  refine ⟨⌊v/r⌋₊+1,mem_range.mpr (Nat.succ_lt_succ (Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right hu hr.le)))),?_⟩
  have h₁ := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hv hr.le))
  have h₂ := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (v / r))
  push_cast
  constructor <;> linarith

/-- Uniform conversion in both directions. A fixed shift of the indices
can discard any prescribed finite initial segment of primes. -/
theorem cost_index (b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ,
      ((i:ℝ)/size N ≤ 1 → cost N (i+b) ≤ (i:ℝ)/size N + ε) ∧
      (cost N (i+b) ≤ 1 → (i:ℝ)/size N ≤ cost N (i+b) + ε) := by
  let r := ε/3
  have hr : 0 < r := by unfold r; positivity
  have hh : 3*r = ε := by unfold r; ring
  have hg := (eventually_all_finset (range (⌊1/r⌋₊+2))).mpr fun j _ =>
    at_threshold hr (show 0 < (j+1:ℝ)*r by positivity) b
  filter_upwards [hg,size_top.eventually (eventually_gt_atTop 0)] with N hn hs i
  constructor
  · intro h
    obtain ⟨j,hj,hl,hu⟩ := grid hr (by positivity) h
    rw [hh] at hu
    exact ((hn j hj i).1 hl).trans hu
  intro h
  obtain ⟨j,hj,hl,hu⟩ := grid hr (cost_nonneg N _) h
  rw [hh] at hu
  exact ((hn j hj i).2 hl).trans hu

end NumberTheory.Counting.SelfPowers
