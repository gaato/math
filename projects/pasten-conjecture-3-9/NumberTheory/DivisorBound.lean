module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A subpower bound for the divisor function
-/

@[expose] public section
namespace NumberTheory

noncomputable section
open Real Finset Filter Topology

variable {δ : ℝ}

private theorem divisor_local (hd : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ K : ℕ, ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      (k:ℝ)+1 ≤ (if p < K then C else 1) * ((p:ℝ)^k)^δ := by
  have hh : 1 < (2:ℝ)^δ := one_lt_rpow (by norm_num) hd
  obtain ⟨A,hA⟩ := (tendsto_pow_const_div_const_pow_of_one_lt 1 hh).bddAbove_range
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 2))
  refine ⟨(|A|+1)*2^δ,one_le_mul_of_one_le_of_one_le (by simp) hh.le,K,fun p hp k => ?_⟩
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [← rpow_natCast_mul (by positivity),mul_comm (k:ℝ),rpow_mul_natCast (by positivity)]
  split
  · have h : (↑(k+1:ℕ):ℝ)^1 / (2^δ)^(k+1) ≤ A := hA (Set.mem_range_self _)
    rw [pow_one,Nat.cast_add,Nat.cast_one,div_le_iff₀ (by positivity)] at h
    refine h.trans ?_
    rw [pow_succ',← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) (by positivity))
      (pow_le_pow_left₀ (by positivity) (rpow_le_rpow (by norm_num) hp' hd.le) _) (by positivity)
      (by positivity)
  rename_i h
  rw [one_mul]
  exact le_trans (by exact_mod_cast (show k+1 ≤ 2^k from Nat.lt_two_pow_self))
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (hK p (le_of_not_gt h)) k)

private theorem rpow_product (f : ℕ → ℕ) (s : Finset ℕ) (δ : ℝ) :
    (∏ p ∈ s, (f p:ℝ)^δ) = (↑(∏ p ∈ s, f p):ℝ)^δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp,prod_insert hp,Nat.cast_mul,mul_rpow (by positivity) (by positivity),ih]

/-- The number of divisors is bounded by a constant times any fixed
positive power of the input, uniformly in positive integers. -/
theorem divisor_bound (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ C * (n:ℝ)^δ := by
  obtain ⟨C,hC,K,h⟩ := divisor_local hd
  have hc := zero_lt_one.trans_le hC
  refine ⟨C^K,by positivity,fun n hn => ?_⟩
  rw [Nat.card_divisors hn.ne',Nat.cast_prod]
  refine le_trans (prod_le_prod₀ (g := fun p : ℕ => (if p < K then C else 1) * ((p:ℝ)^n.factorization p)^δ)
     (fun _ _ => by positivity) (fun p hp => ?_)) ?_
  · rw [Nat.cast_add,Nat.cast_one]
    exact h p (Nat.prime_of_mem_primeFactors hp) (n.factorization p)
  rw [prod_mul_distrib,prod_ite,prod_const,prod_const,one_pow,mul_one]
  have he := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod,Nat.support_factorization] at he
  simp_rw [← Nat.cast_pow]
  rw [rpow_product,he]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_right₀ hC
  simpa using card_le_card (show n.primeFactors.filter (· < K) ⊆ range K from
    fun _ hp => mem_range.mpr (mem_filter.mp hp).2)

end

end NumberTheory
