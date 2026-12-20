module

public import NumberTheory.ValuationEquations.Axis

/-!
# The sign law for the number of integer solutions
-/

@[expose] public section
namespace NumberTheory.ValuationEquations

variable {p q : ℕ} {A B : ℤ}

/-- In the positive case, use the prime exponents of p^A q^B as weights. -/
theorem positive_spectrum (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < A) (hb : 0 < B) (k : ℕ) :
    ∃ T U : ℤ, (nodes p q A B T U).ncard = k := by
  let N := p^A.toNat * q^B.toNat
  have h₁ : A.toNat ≠ 0 := by omega
  have h₂ : B.toNat ≠ 0 := by omega
  have hn : 1 < N := (Nat.one_lt_pow h₁ hp.one_lt).trans_le
    (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _))
  have hs : N.primeFactors = {p,q} := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Nat.primeFactors_prime_pow h₁ hp,Nat.primeFactors_prime_pow h₂ hq]
    simp
  have hf : N.factorization = Finsupp.single p A.toNat + Finsupp.single q B.toNat := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      hp.factorization_pow,hq.factorization_pow]
  have hf₁ : (N.factorization p:ℤ) = A := by simp [hf,hpq,ha.le]
  have hf₂ : (N.factorization q:ℤ) = B := by simp [hf,hpq.symm,hb.le]
  let R : ℤ := record N k
  have he : nodes p q A B (A*R) (B*R) = common N R := by
    ext t
    simp [nodes,common,hs,hf₁,hf₂,mul_sub]
    omega
  exact ⟨A*R,B*R,by rw [he]; exact common_card hn k⟩

/-- In particular this dichotomy holds without assuming gcd(A,B) = 1. -/
theorem sign_law_nonzero (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < A) (hb : B ≠ 0) (k : ℕ) :
    (∃ T U : ℤ, (nodes p q A B T U).encard = k) ↔ 0 < B ∨ k ≤ 2 := by
  simp only [← (nodes_finite hp ha _ _).cast_ncard_eq,ENat.natCast_inj]
  rcases hb.lt_or_gt with hneg|hpos
  · rw [opposite_spectrum hp hq hpq ha hneg, or_iff_right hneg.not_gt]
  exact iff_of_true (positive_spectrum hp hq hpq ha hpos k) (.inl hpos)

/-- The numbers of nonzero integer solutions as both right-hand sides vary. -/
theorem sign_law (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < A) (B : ℤ) (k : ℕ) :
    (∃ T U : ℤ, (nodes p q A B T U).encard = k) ↔ 0 ≤ B ∨ k ≤ 2 := by
  by_cases hb : B = 0
  · subst B
    obtain ⟨T,_,h⟩ := axis_spectrum hp hq hpq ha k 0
    exact iff_of_true ⟨A*T,0,h⟩ (.inl le_rfl)
  rw [sign_law_nonzero hp hq hpq ha hb]
  omega

end NumberTheory.ValuationEquations
