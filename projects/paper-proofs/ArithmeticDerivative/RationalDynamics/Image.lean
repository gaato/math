module

public import ArithmeticDerivative.RationalDynamics.Clearing
public import ArithmeticDerivative.Dynamics.Reciprocal

/-!
# The image of the rational logarithmic derivative

Ufnarovski and Åhlander, *How to Differentiate a Number* (2003),
Theorem 18. We also allow zero slope and choose a positive solution.
-/

@[expose] public section
namespace ArithmeticDerivative.RationalDynamics

open NumberTheory
open Finset

variable {x y s : ℚ} {n m : ℕ}

theorem clears_L (h : ∀ p ∈ n.primeFactors, p ∣ m) : (L n).den ∣ m := by
  refine den_dvd.mpr ⟨∑ p ∈ n.primeFactors, ((n.factorization p * (m / p) : ℕ) : ℤ), ?_⟩
  rw [L, Finsupp.sum, Nat.support_factorization, mul_sum, Int.cast_sum]
  refine sum_congr rfl fun p hp => ?_
  have hn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have he : ((m/p : ℕ) : ℚ)*p = m := by exact_mod_cast Nat.div_mul_cancel (h _ hp)
  rw [Int.cast_natCast, Nat.cast_mul,← he]
  field_simp

/-- The logarithmic derivative always has squarefree denominator. -/
theorem slope_squarefree (x : ℚ) : Squarefree (Lq x).den := by
  let s := x.num.natAbs.primeFactors ∪ x.den.primeFactors
  let m := ∏ p ∈ s, p
  have hs : PrimeSet s := by
    intro p hp
    rcases mem_union.mp hp with h|h <;> exact Nat.prime_of_mem_primeFactors h
  apply Squarefree.squarefree_of_dvd _ hs.squarefree_prod
  obtain ⟨a,ha⟩ := den_dvd.mp (clears_L (n := x.num.natAbs) (m := m)
    (fun p h => dvd_prod_of_mem (fun q => q) (s := s) (mem_union_left _ h)))
  obtain ⟨b,hb⟩ := den_dvd.mp (clears_L (n := x.den) (m := m)
    (fun p h => dvd_prod_of_mem (fun q => q) (s := s) (mem_union_right _ h)))
  exact den_dvd.mpr ⟨a-b,by rw [Lq,mul_sub,ha,hb,Int.cast_sub]⟩

@[simp] theorem slope_inv (x : ℚ) : Lq x⁻¹ = -Lq x := by
  by_cases h : x = 0
  · simp [h]
  exact eq_neg_of_add_eq_zero_left (by rw [← Lq_mul (inv_ne_zero h) h,inv_mul_cancel₀ h,Lq_one])

theorem slope_div (hx : x ≠ 0) (hy : y ≠ 0) : Lq (x/y) = Lq x - Lq y := by
  rw [div_eq_mul_inv, Lq_mul hx (inv_ne_zero hy),slope_inv,sub_eq_add_neg]

theorem slope_zpow (x : ℚ) (i : ℤ) : Lq (x^i) = i * Lq x := by
  cases i with
  | ofNat i => simp [Lq_pow]
  | negSucc i => simp [zpow_negSucc,Lq_pow]; ring

theorem bezout (hc : n.Coprime m) (hn : 0 < n) (hm : 0 < m) :
    (n.gcdA m : ℚ)*(1/m) + (n.gcdB m : ℚ)*(1/n) = 1/(n*m) := by
  have h := Nat.gcd_eq_gcd_ab n m
  rw [hc.gcd_eq_one] at h
  have he := congrArg (Int.cast : ℤ → ℚ) h
  push_cast at he
  field_simp
  linarith

/-- Bézout combines the prime slopes, with signed integral powers. -/
theorem reciprocal_slope (h : Squarefree n) :
    ∃ x : ℚ, 0 < x ∧ Lq x = 1/n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n = 1
    · subst n
      refine ⟨((2 : ℕ) : ℚ)^2, by norm_num,?_⟩
      rw [Lq_pow,Lq_natCast,L_prime Nat.prime_two]
      norm_num
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨hc,_,hm⟩ := Nat.squarefree_mul_iff.mp h
    have hm' := Nat.pos_of_ne_zero hm.ne_zero
    obtain ⟨x,hx,hx'⟩ := ih m (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm') hm
    have hp' : 0 < (p : ℚ) := by exact_mod_cast hp.pos
    refine ⟨x^(p.gcdA m)*(p : ℚ)^(p.gcdB m),mul_pos (zpow_pos hx _) (zpow_pos hp' _),?_⟩
    rw [Lq_mul (zpow_ne_zero _ hx.ne') (zpow_ne_zero _ hp'.ne'),slope_zpow,slope_zpow,hx',Lq_natCast,L_prime hp,
      Nat.cast_mul, bezout hc hp.pos hm']

/-- Ufnarovski and Åhlander, Theorem 18, including zero. -/
theorem image_iff :
    (∃ x : ℚ, 0 < x ∧ Lq x = s) ↔ Squarefree s.den := by
  refine ⟨fun ⟨x,_,hx⟩ => hx ▸ slope_squarefree x,fun h => ?_⟩
  obtain ⟨x,hx,hx'⟩ := reciprocal_slope h
  exact ⟨x^s.num,zpow_pos hx _,by rw [slope_zpow,hx',← mul_div_assoc,mul_one,s.num_div_den]⟩

/-- At a fixed nonzero solution the fiber consists of constant multiples. -/
theorem same_slope_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    Lq x = Lq y ↔ Dq (x/y) = 0 := by
  rw [Dq, slope_div hx hy,mul_eq_zero,or_iff_right (div_ne_zero hx hy), sub_eq_zero]

end ArithmeticDerivative.RationalDynamics
