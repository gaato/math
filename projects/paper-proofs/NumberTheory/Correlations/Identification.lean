module

public import NumberTheory.Correlations.PairSums

/-!
# The coefficient determines the nonnegative shift

For positive shifts this is the special case of the two-shift ratio
criterion in which both denominators are one. Strict monotonicity
under divisibility then distinguishes zero.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations
open Finset Filter Topology Real PrimeSeries Distribution

theorem coefficient_inj_pos {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : coefficient a = coefficient b) : a = b := by
  simpa using coefficient_diff_ratio ha one_ne_zero hb one_ne_zero
    (congrArg (· - coefficient 1) he)

theorem coefficient_mono {a b : ℕ} (h : a ∣ b) : coefficient a ≤ coefficient b := by
  refine hasSum_le (fun z => ?_) (pair_series a) (pair_series b)
  unfold entry
  split
  · refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity))
      (pairMass_pos _).le
    exact (by
      by_cases hv : (modulus z.1).gcd (modulus z.2) ∣ a
      · rw [bit_yes hv,bit_yes (hv.trans h)]
      rw [bit_no hv]
      exact bit_nonneg _)
  exact le_rfl

theorem coefficient_strict {a b : ℕ} (h : a ∣ b) (hne : a ≠ b) :
    coefficient a < coefficient b := by
  have ha : a ≠ 0 := fun hz => hne (hz.trans (Nat.eq_zero_of_zero_dvd (hz ▸ h)).symm)
  by_cases hb : b = 0
  · rw [hb]
    have hv := prime_increment Nat.prime_two ha
    have ht := gain_pos Nat.prime_two (a.factorization 2 + 1)
    exact lt_of_lt_of_le (by linarith : coefficient a < coefficient (2*a))
      (coefficient_mono (dvd_zero _))
  exact lt_of_le_of_ne (coefficient_mono h) (fun he => hne (coefficient_inj_pos ha hb he))

/-- A single limiting second-order statistic distinguishes all nonnegative shifts. -/
theorem coefficient_injective : Function.Injective coefficient := by
  intro a b he
  by_cases ha : a = 0
  · by_contra hn
    exact (coefficient_strict (ha ▸ dvd_zero b : b ∣ a) (Ne.symm hn)).ne he.symm
  by_cases hb : b = 0
  · exact False.elim ((coefficient_strict (hb ▸ dvd_zero a : a ∣ b) (hb ▸ ha)).ne he)
  exact coefficient_inj_pos ha hb he

end NumberTheory.Correlations
