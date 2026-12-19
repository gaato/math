module

public import ArithmeticDerivative.Dynamics.Cycles
public import NumberTheory.Reciprocals.Pairs

/-!
# From two-cycles to Erdős problem 307 and back

The reverse direction uses coprimality to identify the numerator of each
reciprocal sum with the denominator of the other. Disjointness follows.
-/

@[expose] public section
namespace ArithmeticDerivative

open NumberTheory

def HasTwoCycle : Prop := ∃ m n, TwoCycle m n

theorem L_squarefree {n : ℕ} (h : Squarefree n) : L n = S n.primeFactors := by
  unfold L Finsupp.sum S
  rw [Nat.support_factorization]
  refine Finset.sum_congr rfl fun p hmem => ?_
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hmem
  simp only [Nat.factorization_eq_one_of_squarefree h hp hd, Nat.cast_one]

theorem D_eq_reciprocalNumerator {n : ℕ} (h : Squarefree n) : D n = reciprocalNumerator n := by
  apply Nat.cast_injective (R := ℚ)
  rw [cast_D,L_squarefree h,cast_reciprocalNumerator]

theorem sum_eq_L_prod {s : Finset ℕ} (hs : PrimeSet s) :
    S s = L (∏ p ∈ s, p) := by
  rw [L_squarefree hs.squarefree_prod, Nat.primeFactors_prod hs]

theorem TwoCycle.reciprocalPair {m n : ℕ} (h : TwoCycle m n) :
    ReciprocalPair m.primeFactors n.primeFactors := by
  refine ⟨primeSet_factors _, primeSet_factors _, ?_⟩
  rw [← L_squarefree h.squarefree, ← L_squarefree h.symm.squarefree]
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast h.ne_zero
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast h.symm.ne_zero
  apply mul_left_cancel₀ (mul_ne_zero hm hn)
  calc
    _ = (m * L m) * (n * L n) := by ring
    _ = _ := by rw [← cast_D, ← cast_D, h.2.1, h.2.2, mul_comm, mul_one]

theorem twoCycle_of_reciprocalPair {s t : Finset ℕ} (h : ReciprocalPair s t) :
    TwoCycle (∏ p ∈ s, p) (∏ q ∈ t, q) := by
  refine ⟨?_,(D_eq_reciprocalNumerator h.1.squarefree_prod).trans h.cross,
    (D_eq_reciprocalNumerator h.2.1.squarefree_prod).trans h.symm.cross⟩
  intro he
  have hc := coprime_reciprocalNumerator h.1.squarefree_prod
  rw [h.cross,← he,Nat.coprime_self] at hc
  have hh := h.cross
  rw [← he,hc] at hh
  simp [reciprocalNumerator] at hh

theorem twoCycle_of_squarefree {m n : ℕ} (hm : Squarefree m) (hn : Squarefree n)
    (h : L m * L n = 1) : TwoCycle m n := by
  rw [L_squarefree hm,L_squarefree hn] at h
  have hp : ReciprocalPair m.primeFactors n.primeFactors := ⟨primeSet_factors _,primeSet_factors _,h⟩
  simpa only [Nat.prod_primeFactors_of_squarefree hm,Nat.prod_primeFactors_of_squarefree hn]
    using twoCycle_of_reciprocalPair hp

/-- Existence on either side would settle the other question. -/
theorem hasTwoCycle_iff_hasReciprocalPair : HasTwoCycle ↔ HasReciprocalPair := by
  constructor
  · rintro ⟨m, n, h⟩
    exact ⟨_, _, h.reciprocalPair⟩
  · rintro ⟨s, t, h⟩
    exact ⟨_, _, twoCycle_of_reciprocalPair h⟩

/-- The exact inverse-sum formulation used in the formal conjectures registry. -/
theorem hasTwoCycle_iff_erdos307 : HasTwoCycle ↔ ∃ s t : Finset ℕ,
    (∀ p ∈ s, Nat.Prime p) ∧ (∀ q ∈ t, Nat.Prime q) ∧
      1 = (∑ p ∈ s, (p : ℚ)⁻¹) * (∑ q ∈ t, (q : ℚ)⁻¹) := by
  rw [hasTwoCycle_iff_hasReciprocalPair]
  simp only [HasReciprocalPair, ReciprocalPair, PrimeSet, S, one_div, eq_comm (a := (1 : ℚ))]

end ArithmeticDerivative
