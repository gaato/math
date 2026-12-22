module

public import ArithmeticDerivative.RationalDynamics.Density
import ArithmeticDerivative.Concentration.Support
import ArithmeticDerivative.Distribution.Sieve
import NumberTheory.PrimePairs.Counts

/-!
# Independent variation of a slope and its logarithmic derivative

First approximate the required derivative using a squarefree denominator.
Multiplying by a ratio of large primes changes the slope while perturbing
its logarithmic derivative arbitrarily little.
-/

@[expose] public section
namespace ArithmeticDerivative.RationalDynamics

open NumberTheory
open Real Filter Finset NumberTheory.PrimePairs
open scoped Topology

variable {a b z ε : ℝ}

/-- Ratios of two arbitrarily large primes approximate every positive real. -/
theorem large_prime_ratio (ha : 0 < a) (hab : a < b) (M : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ M < p ∧ M < q ∧ a < (p : ℝ)/q ∧ (p : ℝ)/q < b := by
  obtain ⟨u,hu,hu'⟩ := exists_between hab
  have hp (t : ℝ) (ht : 0 < t) : Tendsto (primeCount 1 0 t) atTop (𝓝 t) := by
    simpa using primeCount_limit (by decide : 0 < 1) (Nat.coprime_one_right 0) ht.le
  obtain ⟨N,hN⟩ := eventually_atTop.mp (((hp a ha).eventually_lt
    (hp u (ha.trans hu)) hu).and ((tendsto_id.const_mul_atTop ha).eventually
      (eventually_gt_atTop (M : ℝ))))
  obtain ⟨T,hT⟩ := exists_nat_gt N
  obtain ⟨q,hq,hq'⟩ := Nat.exists_infinite_primes (max T (M+2))
  have hq₁ : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  obtain ⟨hh,hm⟩ := hN q (hT.le.trans (by exact_mod_cast (show T ≤ q by omega)))
  have hs : 0 < NumberTheory.PrimePairs.scale q := div_pos (log_pos hq₁) (by linarith)
  have hcard := (mul_lt_mul_iff_left₀ hs).mp hh
  obtain ⟨p,hp₁,hp₂⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp hcard)
  have hq₀ : 0 < (q : ℝ) := by linarith
  have hu₀ := ha.trans hu
  obtain ⟨hp',he,hv⟩ := (mem_primes (by positivity : 0 ≤ u*q)).mp hp₁
  have hlow : a*q < p := lt_of_not_ge fun h =>
    hp₂ ((mem_primes (by positivity : 0 ≤ a*q)).mpr ⟨hp',he,h⟩)
  exact ⟨p,q,hp',hq',by exact_mod_cast lt_trans hm hlow,by omega,
    (lt_div_iff₀ hq₀).mpr hlow, ((div_le_iff₀ hq₀).mpr hv).trans_lt hu'⟩

/-- Choose a positive rational with squarefree denominator and prescribed
logarithmic derivative to within ε. -/
theorem approximate_slope (z : ℝ) (he : 0 < ε) :
    ∃ s : ℚ, 0 < s ∧ Squarefree s.den ∧ |(Lq s : ℝ)-z| < ε := by
  obtain ⟨U,hU,_,h⟩ := NumberTheory.Distribution.large_prime_sum 0 (-z)
  let m := ∏ p ∈ U, p
  have hm : Squarefree m := PrimeSet.squarefree_prod hU
  have hv : 0 ≤ z + (L m : ℝ) := by
    rw [← sum_eq_L_prod hU,S]
    push_cast
    linarith
  obtain ⟨p,k,hp,_,ha⟩ := Concentration.approximate_power 0 hv he
  have h₁ := Nat.pos_of_ne_zero hm.ne_zero
  have h₂ := hp.pos
  refine ⟨((p^k : ℕ) : ℚ)/m,by positivity,?_,?_⟩
  · apply Squarefree.squarefree_of_dvd _ hm
    exact den_dvd.mpr ⟨(p^k : ℕ),by rw [Int.cast_natCast,mul_div_cancel₀ _ (by positivity)]⟩
  rw [slope_div (by positivity) (by positivity),Lq_natCast,Lq_natCast,Rat.cast_sub]
  rwa [show (L (p^k) : ℝ) - (L m : ℝ) - z = (L (p^k) : ℝ) - (z+(L m : ℝ)) by ring]

private theorem squarefree_ratio {s : ℚ} (hs : Squarefree s.den)
    {p q : ℕ} (hq : q.Prime) (h : s.den < q) :
    Squarefree (s*((p : ℚ)/q)).den := by
  have hc := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt s.den_pos h)
  have hq' := hq.pos
  have hm : Squarefree (s.den*q) :=
    Nat.squarefree_mul_iff.mpr ⟨hc.symm,hs,hq.prime.squarefree⟩
  apply Squarefree.squarefree_of_dvd _ hm
  apply den_dvd.mpr
  refine ⟨s.num*p,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_mul_mul_comm,
    s.den_mul_eq_num,mul_div_cancel₀ _ (by positivity)]

theorem vary_positive (ha : 0 < a) (hab : a < b) (z : ℝ) (he : 0 < ε) :
    ∃ t : ℚ, Squarefree t.den ∧ a < (t : ℝ) ∧ (t : ℝ) < b ∧ |(Lq t : ℝ) - z| < ε := by
  obtain ⟨s,hs,hd,h⟩ := approximate_slope z (half_pos he)
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  obtain ⟨M,hM⟩ := exists_nat_gt (1/(ε/2))
  obtain ⟨p,q,hp,hq,hp₁,hq₁,hp₂,hq₂⟩ := large_prime_ratio
    (div_pos ha hs') ((div_lt_div_iff_of_pos_right hs').mpr hab) (max M s.den)
  have small (r : ℕ) (hr : M < r) : 1/(r : ℝ) < ε/2 := by
    have hr' : 0 < r := by omega
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ (half_pos he)).mp (hM.trans (by exact_mod_cast hr))
  have hp' := hp.pos
  have hq' := hq.pos
  refine ⟨s*((p : ℚ)/q),squarefree_ratio hd hq (by omega),?_,?_,?_⟩
  · push_cast
    rw [mul_comm]; exact (div_lt_iff₀ hs').mp hp₂
  · push_cast
    rw [mul_comm]; exact (lt_div_iff₀ hs').mp hq₂
  rw [Lq_mul hs.ne' (by positivity),slope_div (by positivity) (by positivity),
    Lq_natCast,Lq_natCast,L_prime hp,L_prime hq]
  push_cast
  rw [abs_lt] at h ⊢
  constructor <;> linarith [small p (by omega),small q (by omega),
    show 0 < 1/(p : ℝ) by positivity,show 0 < 1/(q : ℝ) by positivity]

theorem nearby_slope_dense (z : ℝ) (he : 0 < ε) :
    DenseInputs (fun t => Squarefree t.den ∧ |(Lq t : ℝ) - z| < ε) := by
  apply dense_iff_exists_between.mpr
  intro a b hab
  have pos {a b : ℝ} (hb : 0 < b) (hab : a < b) :
      ∃ t : ℚ, Squarefree t.den ∧ |(Lq t : ℝ) - z| < ε ∧ a < (t : ℝ) ∧ (t : ℝ) < b := by
    obtain ⟨v,hv,hv'⟩ := exists_between (max_lt hab hb)
    obtain ⟨t,ht,ha,hb,h⟩ := vary_positive ((le_max_right _ _).trans_lt hv) hv' z he
    exact ⟨_,ht,h,((le_max_left _ _).trans_lt hv).trans ha,hb⟩
  by_cases hb : 0 < b
  · obtain ⟨t,ht,h,h₁,h₂⟩ := pos hb hab
    exact ⟨t,⟨t,⟨ht,h⟩,rfl⟩,h₁,h₂⟩
  obtain ⟨t,ht,h,h₁,h₂⟩ := pos (show 0 < -a by linarith) (neg_lt_neg hab)
  exact ⟨-(t : ℝ),⟨-t,by simpa using And.intro ht h,Rat.cast_neg _⟩,by linarith,by linarith⟩

end ArithmeticDerivative.RationalDynamics
