module

public import ArithmeticDerivative.RationalFibers.UnitHeights

/-!
# A small odd prime in a large numerator of bounded denominator
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.RationalFibers.RunnerUp
open Finset Filter NumberTheory.RationalHeight
open scoped Classical

variable {p : ℕ}

open Real NumberTheory

/-- A coarse consequence of the prime number theorem. -/
private theorem short_primes :
    ∀ᶠ p : ℕ in atTop, 16 * (primes 1 (16*p)).card ≤ p := by
  have ht := (primes_limit 1).eventually (gt_mem_nhds
    (by norm_num : 1/(↑(1:ℕ):ℝ) < 2))
  have hh := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop 512)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (ht.and hh)
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0] with p hp hpos
  obtain ⟨h₁,h₂⟩ := hm (16*p) (by omega)
  change 512 ≤ log ↑(16*p:ℕ) at h₂
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at h₁
  have hl := (mul_le_mul_of_nonneg_left h₂
    (Nat.cast_nonneg (α := ℝ) (primes 1 (16*p)).card)).trans h₁.le
  push_cast at hl
  have hle : 16*((primes 1 (16*p)).card:ℝ) ≤ p := by linarith
  exact_mod_cast hle

private theorem small_sum {s : Finset ℕ} (hp : 0 < p)
    (hs : ∀ q ∈ s, q.Prime ∧ p ≤ q) (hc : s.card ≤ p)
    (hπ : 16 * (primes 1 (16*p)).card ≤ p) :
    S s ≤ 1/8 := by
  let u := s.filter (fun q => q ≤ 16*p)
  have hh : u ⊆ primes 1 (16*p) := by
    intro q hq
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    exact (mem_primes (by decide)).mpr ⟨(hs q hq).1,by simpa⟩
  have hu : 16*u.card ≤ p := (Nat.mul_le_mul_left _ (card_le_card hh)).trans hπ
  have hv : (s \ u).card ≤ p := (card_le_card sdiff_subset).trans hc
  rw [S,← sum_sdiff (filter_subset (fun q => q ≤ 16*p) s)]
  have h₁ : (∑ q ∈ s \ u, (1:ℚ)/q) ≤ 1/16 := by
    calc
      _ ≤ ∑ _ ∈ s \ u, (1:ℚ)/(16*p) := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hq,hn⟩ := mem_sdiff.mp hq
        have hlt : 16*p < q := lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hq,h⟩))
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hlt.le)
      _ ≤ 1/16 := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [show ((s \ u).card:ℚ) ≤ p by exact_mod_cast hv]
  have h₂ : (∑ q ∈ u, (1:ℚ)/q) ≤ 1/16 := by
    calc
      _ ≤ ∑ _ ∈ u, (1:ℚ)/p := by
        refine sum_le_sum fun q hq => ?_
        exact one_div_le_one_div_of_le (by positivity)
          (Nat.cast_le.mpr (hs q (mem_filter.mp hq).1).2)
      _ ≤ 1/16 := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [show 16*(u.card:ℚ) ≤ p by exact_mod_cast hu]
  exact (add_le_add h₁ h₂).trans (by norm_num)

private theorem odd_sum {n : ℕ} (hn : 0 < n) (hs : Squarefree n)
    (hd : 7*n ≤ 8*D n) : 1/4 ≤ S (n.primeFactors.erase 2) := by
  have hh : (7:ℚ)*n ≤ 8*D n := by exact_mod_cast hd
  rw [cast_D,L_squarefree hs] at hh
  have hl : (7:ℚ)/8 ≤ S n.primeFactors := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < n by positivity)
    linarith
  by_cases h₂ : 2 ∈ n.primeFactors
  · rw [S,← add_sum_erase _ _ h₂,Nat.cast_ofNat] at hl
    unfold S
    linarith
  rw [erase_eq_of_notMem h₂]
  linarith

/-- A large squarefree integer with slope at least 7/8 has an odd
prime factor p with p^p smaller than any prescribed fraction of n. -/
theorem small_factor (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, Squarefree n → 7*n ≤ 8*D n →
      ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ∣ n ∧ R*p^p < n := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 short_primes
  let u := max R m
  filter_upwards [eventually_gt_atTop (R*u^u)] with n hn hs hd
  have hn' : 0 < n := by omega
  let s := n.primeFactors.erase 2
  have hl : 1/4 ≤ S s := odd_sum hn' hs hd
  have hne : s.Nonempty := by
    by_contra! h
    norm_num [h,S] at hl
  let p := s.min' hne
  have hp : p ∈ s := min'_mem s hne
  obtain ⟨h₂,hm'⟩ := mem_erase.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hm'
  refine ⟨p,hpr,lt_of_le_of_ne hpr.two_le (Ne.symm h₂),Nat.dvd_of_mem_primeFactors hm',?_⟩
  by_cases hu : p ≤ u
  · exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hu p).trans
      (Nat.pow_le_pow_right (hpr.pos.trans_le hu) hu))).trans_lt hn
  have hbig : p < s.card := by
    by_contra! hc
    have he := small_sum hpr.pos (s := s) (fun q hq =>
      ⟨Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2,min'_le s q hq⟩) hc
      (hm p ((le_max_right R m).trans (le_of_not_ge hu)))
    linarith
  have hprod : p ^ s.card ≤ ∏ q ∈ s, q := by
    rw [← prod_const]
    exact prod_le_prod fun q hq => min'_le s q hq
  have hdiv : ∏ q ∈ s, q ∣ n :=
    (prod_dvd_prod_of_subset s n.primeFactors (fun q => q) (erase_subset ..)).trans
      (Nat.prod_primeFactors_dvd n)
  calc
    _ < p*p^p := Nat.mul_lt_mul_of_pos_right
      ((le_max_left R m).trans_lt (lt_of_not_ge hu)) (pow_pos hpr.pos _)
    _ = p^(p+1) := (pow_succ' ..).symm
    _ ≤ p^s.card := Nat.pow_le_pow_right hpr.pos hbig
    _ ≤ n := hprod.trans (Nat.le_of_dvd hn' hdiv)

theorem small_numerator (R : ℕ) :
    ∃ K : ℕ, ∀ y ∈ exceptions, B y ≤ R → K < y.num.natAbs →
      ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ∣ A y ∧ R*p^p < A y := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (small_factor R)
  refine ⟨m+32*R,fun y hy hb hu => ?_⟩
  have hd := (Nat.le_of_dvd (show 0 < 4 * B y by have := B_pos y; positivity)
    (den_dvd y)).trans (Nat.mul_le_mul_left _ hb)
  obtain ⟨k,hk,he⟩ := unit_shape hy.1
  have hp := D_pos hy.2
  rw [hk] at hp
  have hk' : y.num.natAbs ≤ y.num.natAbs*k := Nat.le_mul_of_pos_right _
    (Nat.pos_of_mul_pos_left hp)
  obtain ⟨p,hp,ho,hv,hl⟩ := hm y.num.natAbs (by omega) (unit_squarefree hy.1) (by omega)
  exact ⟨p,hp,ho,hv.trans (num_dvd y),hl.trans_le (Nat.le_of_dvd (A_pos hy.1) (num_dvd y))⟩

end ArithmeticDerivative.RationalFibers.RunnerUp
