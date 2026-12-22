module

public import NumberTheory.Counting.SelfPowers.LogProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The natural scale for the count of products of prime self-powers

For L = log N the exponent c/(√L log L) makes the logarithm of the
partition product and the Rankin penalty both of order √L / log L.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.SelfPowers

open Real Filter Topology Finset Rankin PrimeSeries PrimePairs

def volume (N : ℕ) := √(log N) / log (log N)

def weight (N : ℕ) := √(log N) * log (log N)

def logPartition (c : ℝ) (N : ℕ) :=
  ∑ p ∈ primes 1 1 N, loss (p * log p * (c / weight N))

theorem volume_top : Tendsto volume atTop atTop := by
  refine (tendsto_sqrt_atTop.comp size_top).congr' ?_
  filter_upwards [log_top.eventually (eventually_gt_atTop 1)] with N hn
  simp only [Function.comp_apply,size,volume,sqrt_div (log_natCast_nonneg N),
    sqrt_sq (log_pos hn).le]

theorem weight_top : Tendsto weight atTop atTop :=
  (tendsto_sqrt_atTop.comp log_top).atTop_mul_atTop₀ (tendsto_log_atTop.comp log_top)

theorem balance {N : ℕ} (h : 1 < log N) : weight N * volume N = log N := by
  unfold weight volume
  have ht := log_pos h
  rw [mul_assoc,mul_div_cancel₀ _ ht.ne',mul_self_sqrt (log_natCast_nonneg N)]

private theorem in_range (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, weight N / c ≤ N := by
  filter_upwards [log_top.eventually (eventually_gt_atTop 1),
      weight_top.eventually (eventually_gt_atTop 0),
      volume_top.eventually (eventually_ge_atTop (1/c))] with N hn hw hv
  rw [← mul_one_div]
  exact (mul_le_mul_of_nonneg_left hv hw.le).trans ((balance hn).le.trans
    (log_le_self (Nat.cast_nonneg N)))

private theorem ratio {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => log (weight N / c) / log (log N)) atTop (𝓝 (1/2)) := by
  have hl := tendsto_log_atTop.comp log_top
  have h := ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl).const_add (1/2)).sub
    ((tendsto_const_nhds (x := log c)).div_atTop hl)
  rw [sub_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [log_top.eventually (eventually_gt_atTop 1)] with N hn
  have ht := log_pos hn
  have hp := zero_lt_one.trans hn
  simp only [Function.comp_apply,id_eq,weight]
  rw [log_div (by positivity) hc.ne',log_mul (by positivity) ht.ne',log_sqrt hp.le]
  field_simp

private theorem mesh_volume {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => mesh (weight N/c) * volume N) atTop (𝓝 (c/4)) := by
  have h := ((ratio hc).pow 2).const_mul c
  rw [show c * (1 / 2 : ℝ)^2 = c/4 by ring] at h
  refine h.congr' ?_
  filter_upwards [log_top.eventually (eventually_gt_atTop 1)] with N hn
  have ht := log_pos hn
  have hp := zero_lt_one.trans hn
  simp only [mesh,weight,volume]
  field_simp

private theorem through_cutoff (N : ℕ) :
    (range (primes 1 1 N).card).image p = primes 1 1 N := by
  apply eq_of_subset_of_card_le
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    rw [mem_primes (by positivity)]
    exact ⟨prime i,by simp [Nat.ModEq,Nat.mod_one],
      (index_iff (by positivity) i).mpr (mem_range.mp hi)⟩
  · rw [card_image_of_injective _ p_strict.injective,card_range]

private theorem partition_eq (c : ℝ) (N : ℕ) :
    logPartition c N = logProduct (weight N/c) (primes 1 1 N).card := by
  unfold logPartition
  conv_lhs => rw [← through_cutoff N, sum_image p_strict.injective.injOn]
  simp only [logProduct,div_div_eq_mul_div,← mul_div_assoc]

theorem partition_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N => logPartition c N / volume N) atTop (𝓝 (4*zetaTwo/c)) := by
  have h := logProduct_limit (weight_top.atTop_div_const hc)
    ((in_range c).mono fun _ h => card_le_card (primes_mono 1 1 h))
  have hu := h.div (mesh_volume hc) (by positivity)
  rw [show zetaTwo / (c/4) = 4*zetaTwo/c by ring] at hu
  refine hu.congr' ?_
  filter_upwards [(weight_top.atTop_div_const hc).eventually (eventually_gt_atTop 1)] with N hn
  have hlog := log_pos hn
  have hw : 0 < weight N := hc.trans (by simpa using (lt_div_iff₀ hc).mp hn)
  rw [partition_eq]
  simp only [Pi.div_apply,mesh]
  field_simp

end NumberTheory.Counting.SelfPowers
