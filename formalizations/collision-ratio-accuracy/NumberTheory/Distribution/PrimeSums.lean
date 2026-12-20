module

public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Large reciprocal sums and small products over primes
-/

@[expose] public section
namespace NumberTheory.Distribution

open Finset

/-- Even after discarding any fixed initial interval one can
select a finite prime set with arbitrarily large reciprocal sum. -/
theorem large_prime_sum (M : ℕ) (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ (∀ p ∈ S, M < p) ∧
      B < ∑ p ∈ S, 1/(p:ℝ) := by
  let C := ∑ n ∈ range (M+1), 1/(n:ℝ)
  obtain ⟨T,ht⟩ : ∃ T : Finset Nat.Primes, B + C < ∑ p ∈ T, 1 / (p:ℝ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ => by positivity) h)
  let U := T.image (fun p : Nat.Primes => (p:ℕ))
  have hs : ∀ p ∈ U, Nat.Prime p := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact q.property
  refine ⟨U.filter (M < ·),fun p hp => hs p (mem_filter.mp hp).1,
    fun p hp => (mem_filter.mp hp).2,?_⟩
  have hu := sum_filter_add_sum_filter_not U (M < ·) (fun n => 1/(n:ℝ))
  have hv : ∑ n ∈ U with ¬ M < n, 1/(n:ℝ) ≤ C := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    exact fun n hn => mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt (mem_filter.mp hn).2))
  have hw : ∑ n ∈ U, 1/(n:ℝ) = ∑ p ∈ T, 1/(p:ℝ) :=
    sum_image (by intros a _ b _ eq; exact Subtype.ext eq)
  linarith only [ht,hu,hv,hw]

theorem small_product {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ ∏ p ∈ S, (1-1/(p:ℝ)) < ε := by
  obtain ⟨S,hs,_,ht⟩ := large_prime_sum 0 (-Real.log ε)
  refine ⟨S,hs,?_⟩
  have hl : (∑ p ∈ S, -(1/(p:ℝ))) < Real.log ε := by
    rw [sum_neg_distrib]
    linarith
  apply lt_of_le_of_lt _ ((Real.exp_lt_exp.mpr hl).trans_eq (Real.exp_log hε))
  rw [Real.exp_sum]
  apply prod_le_prod₀
  · intro p hp
    have : 1 < (p:ℝ) := by exact_mod_cast (hs p hp).one_lt
    exact sub_nonneg.mpr (div_le_self zero_le_one this.le)
  intro p _
  simpa only [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-(1/(p:ℝ)))

end NumberTheory.Distribution
