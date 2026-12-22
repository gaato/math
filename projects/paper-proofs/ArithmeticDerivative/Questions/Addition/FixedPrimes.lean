module

public import ArithmeticDerivative.Questions.Addition.PairBudget
public import NumberTheory.FixedPrimes
import Mathlib.Tactic.Linarith

/-!
# A second route to the fixed-prime estimate

For a divisor supported on a fixed set of primes, the first copies of
the primes cost only a constant. This turns a radical bound into the
same two-variable inequality as the one used from the Subspace Theorem.
The argument here does not supply a radical bound.
-/

@[expose] public section
namespace ArithmeticDerivative.Height

open Real Filter Finset UniqueFactorizationMonoid NumberTheory.FixedPrimes

private theorem small_part {x u k : ℕ} (hx : 0 < x) (hu : u ∣ x) (hb : Below k u) :
    log u ≤ excess x + ∑ p ∈ range k, log p := by
  obtain ⟨v,rfl⟩ := hu
  have hu : 0 < u := Nat.pos_of_dvd_of_pos (dvd_mul_right ..) hx
  have hv : 0 < v := Nat.pos_of_dvd_of_pos (dvd_mul_left ..) hx
  have he : 0 ≤ excess v := sub_nonneg.mpr (log_le_log
    (Nat.cast_pos.mpr (Nat.radical_pos _)) (Nat.cast_le.mpr (Nat.radical_le_self_iff.mpr hv.ne')))
  have hr : log (radical u : ℕ) ≤ ∑ p ∈ range k, log p := by
    rw [Nat.radical_eq_prod_primeFactors,Nat.cast_prod,
      log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => log_natCast_nonneg p)
    exact fun p hp => mem_range.mpr
      (hb p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  have hm := excess_add_le hu hv
  unfold excess at *
  linarith only [he,hr,hm]

/-- The cutoff depends on the prime set and the loss, never on the two
integers or on the small-prime divisors chosen from them. -/
theorem fixedPrimes_of_radical {H : ℝ → ℝ} (hr : NumberTheory.RadicalBound H) : Bound := by
  intro k ε hε
  let η := min (ε/2) (1/4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η < 1/2 := (min_le_right ..).trans_lt (by norm_num)
  have ht : Tendsto (fun y : ℕ => log y) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (H η)),
    (ht.const_mul_atTop hη).eventually (eventually_ge_atTop
      (2 * ∑ p ∈ range k, log p))] with y hh hb
  intro x hx hy hc u v hu hv h₁ h₂
  have hm := mul_le_mul_of_nonneg_right (show η ≤ ε/2 from min_le_left ..) (log_natCast_nonneg y)
  linarith only [hm,hb,small_part hx hu h₁,small_part (hx.trans hy) hv h₂,
    excess_pair hr hη hη' hx hy hc hh]

end ArithmeticDerivative.Height
