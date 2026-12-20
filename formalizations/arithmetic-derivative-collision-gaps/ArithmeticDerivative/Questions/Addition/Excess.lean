module

public import ArithmeticDerivative.Questions.Addition.Radical

/-!
# Logarithmic height beyond the radical

The part of the arithmetic derivative coming from repeated prime
factors has an exact cost in log(n/rad(n)). The contribution of the
first copy of each prime has a separate elementary cutoff bound.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Height

open Real Finset UniqueFactorizationMonoid

variable {n m k p : ℕ}

def excess (n : ℕ) : ℝ := log n - log (radical n : ℕ)

theorem excess_add_le (hn : 0 < n) (hm : 0 < m) :
    excess n + excess m ≤ excess (n*m) := by
  have h₁ := Nat.radical_pos n
  have h₂ := Nat.radical_pos m
  have hr := Nat.le_of_dvd (Nat.mul_pos h₁ h₂) radical_mul_dvd
  have hl := log_le_log (Nat.cast_pos.mpr (Nat.radical_pos (n*m))) (Nat.cast_le.mpr hr)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at hl
  unfold excess
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  linarith

theorem excess_eq (n : ℕ) :
    excess n = ∑ p ∈ n.primeFactors, ((n.factorization p:ℝ)-1)*log p := by
  rw [excess,Nat.radical_eq_prod_primeFactors,Nat.cast_prod,
    log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero),
    log_nat_eq_sum_factorization n,Finsupp.sum,Nat.support_factorization,← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

private theorem summand (hp : p ∈ n.primeFactors) :
    0 ≤ ((n.factorization p:ℝ)-1)*log p := by
  obtain ⟨h,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h.factorization_pos_of_dvd hn hd))
    (log_natCast_nonneg _)

theorem prime_cost (hn : 0 < n) (hp : p.Prime) :
    (n.factorization p:ℝ)*log p ≤ excess n + log p := by
  rw [excess_eq]
  by_cases hd : p ∣ n
  · have he := single_le_sum (f := fun r => ((n.factorization r:ℝ)-1)*log r)
      (fun _ h => summand h) (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩)
    linarith
  rw [Nat.factorization_eq_zero_of_not_dvd hd,Nat.cast_zero,zero_mul]
  exact add_nonneg (sum_nonneg fun _ h => summand h) (log_natCast_nonneg p)

theorem log_count (n : ℕ) : (n.primeFactors.card:ℝ) ≤ 2 * log n := by
  rw [log_nat_eq_sum_factorization,Finsupp.sum,Nat.support_factorization,mul_sum]
  calc
    _ = ∑ _ ∈ n.primeFactors, (1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro p h
      obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp h
      have h₁ : (1:ℝ) ≤ n.factorization p := by exact_mod_cast hp.factorization_pos_of_dvd hn hd
      have h₂ := log_le_log (by norm_num) (show (2:ℝ) ≤ p by exact_mod_cast hp.two_le)
      exact one_le_two_log_two.trans (mul_le_mul_of_nonneg_left
        (h₂.trans (le_mul_of_one_le_left (log_natCast_nonneg _) h₁)) (by norm_num))

theorem reciprocals (n : ℕ) (hk : 0 < k) :
    ∑ p ∈ n.primeFactors, (1:ℝ)/p ≤ k + 2*log n/k := by
  rw [← sum_filter_add_sum_filter_not n.primeFactors (fun p => p < k)]
  apply add_le_add
  · let s := {p ∈ n.primeFactors | p < k}
    have hl : s.card ≤ k := (card_le_card (t := range k)
      (fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans (card_range k).le
    refine le_trans (sum_le_card_nsmul _ _ 1 fun p hp => ?_) ?_
    · have h := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      exact div_le_self (by norm_num) (by exact_mod_cast h.pos)
    simpa using (Nat.cast_le.mpr hl : (s.card:ℝ) ≤ k)
  · let s := {p ∈ n.primeFactors | ¬ p < k}
    have hl : s.card ≤ n.primeFactors.card := card_le_card (filter_subset ..)
    refine le_trans (sum_le_card_nsmul _ _ (1/(k:ℝ)) fun p hp =>
      one_div_le_one_div_of_le (by positivity)
        (Nat.cast_le.mpr (le_of_not_gt (mem_filter.mp hp).2))) ?_
    rw [nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right ((Nat.cast_le.mpr hl).trans (log_count _)) (by positivity)

theorem slope (hn : 0 < n) :
    (D n:ℝ)/n = ∑ p ∈ n.primeFactors, (n.factorization p:ℝ)/p := by
  rw [D,Nat.cast_sum,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have he : (↑(n/p : ℕ):ℝ)*p = n := by exact_mod_cast Nat.div_mul_cancel hd
  have hp' := h.pos
  rw [Nat.cast_mul,← div_eq_mul_inv]
  field_simp
  rw [mul_assoc,he]

/-- Uniform in n and in the cutoff k. The constant 6 works for
both 2 log 2 and 3 log 3. -/
theorem slope_le {s : ℝ} (hn : 0 < n) (hk : 0 < k) (hs' : s ≤ 6)
    (h : ∀ p ∈ n.primeFactors, s ≤ (p:ℝ)*log p) :
    s*((D n:ℝ)/n) ≤ excess n + 6*(k+2*log n/k) := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (reciprocals n hk)
    (by norm_num : (0:ℝ) ≤ 6)))
  rw [slope hn,excess_eq,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have h₁ : (1:ℝ) ≤ n.factorization p := by exact_mod_cast hq.factorization_pos_of_dvd hn.ne' hd
  have h₂ := mul_le_mul_of_nonneg_left (h p hp) (sub_nonneg.mpr h₁)
  have hpos := hq.pos
  field_simp
  linarith only [h₂,hs']

end ArithmeticDerivative.Height
