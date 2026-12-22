module

import ArithmeticDerivative.Pasten
import Mathlib.Tactic.NormNum.Prime

/-!
# Nondegeneracy and the minimum weight on one sum
-/

open ArithmeticDerivative Pasten

-- Specialize the bound without importing its proof.
example {H : ℝ → ℝ} (hr : NumberTheory.RadicalBound H)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (h : Nonexceptional a b)
    (hc : logThreshold H (1/6) ≤ Real.log ↑(a+b : ℕ)) :
    ∃ e : ℕ, Small a b e ∧ (e:ℝ) < (↑(a+b : ℕ):ℝ) ^ (2/3:ℝ) := by
  obtain ⟨e, _, hs, he⟩ := energy_lt_of_radical_bound hr (by norm_num : (0:ℝ) < 1/6)
    ha hb hab h hc
  rw [show (1:ℝ)/2 + 1/6 = 2/3 by norm_num] at he
  exact ⟨e, hs, he⟩

example : energy 1 1 = ⊤ := energy_one_one

-- The denominator of L(12) is 3, whereas rad(12) = 6.
-- The integral lower bound gives the exact minimum even on this excluded sum.
example (B : ℕ) : Small 1 3 B ↔ 4 ≤ B := by
  constructor
  · intro h
    have hu := h.den_bound (by decide) (by decide) (by decide)
    rw [show (L (1*3*(1+3))).den = 3 by decide +kernel,
      show D (1*3) = 1 by decide +kernel] at hu
    omega
  · intro hb
    apply Small.mono (B := 4) _ hb
    refine ⟨fun p => if p = 3 then 4 else 1,fun p => ?_,?_,?_⟩
    · dsimp only
      split <;> decide
    · unfold AdditiveAt
      decide +kernel
    · unfold W
      decide +kernel

-- The ordinary weights preserve 4 + 35 = 39 and give a nonzero Wronskian.
example : Small 4 35 1 := by
  refine ⟨fun _ => 1,fun _ => le_rfl,?_,?_⟩
  · simp only [AdditiveAt,deriv_ordinary]
    decide +kernel
  · simp only [W,deriv_ordinary]
    decide +kernel

example : energy 1 9 = 2 :=
  energy_prime_pair (p := 3) (q := 5) (by decide) (by decide) (by decide)

example : energy 1 25 = 3 :=
  energy_prime_pair (p := 5) (q := 13) (by decide) (by decide) (by decide)

example : energy 1 121 = 6 :=
  energy_prime_pair (p := 11) (q := 61) (by decide) (by decide) (by decide)

example : energy 1 361 = 10 :=
  energy_prime_pair (p := 19) (q := 181) (by decide) (by decide +kernel) (by decide)

example : ¬ Small 1 121 5 := by
  rw [← energy_le_iff,show energy 1 121 = ↑(6:ℕ) from
    energy_prime_pair (p := 11) (q := 61) (by decide) (by decide) (by decide)]
  exact mt WithTop.coe_le_coe.mp (by decide)

open UniqueFactorizationMonoid Real

-- The half loss holds for arbitrary R when all three terms exceed one.
example {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hab : a.Coprime b)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hc : threshold (ε/2) ≤ log ↑(a+b : ℕ))
    (hr : (1-δ)*log ↑(a+b : ℕ) ≤ log ↑(radical (a*b*(a+b)) : ℕ)) :
    ∃ e : ℕ, energy a b = ↑e ∧ Small a b e ∧
      (e:ℝ) < (↑(a+b : ℕ):ℝ) ^ (1/2+δ/2+ε) := by
  apply half_transfer (by omega) (by omega) hab (fun h => by omega) _ hδ hε hc hr
  rintro ⟨_,_,_,_,_,_,h⟩
  omega

-- A missing case for the finite argument is 1 + 8 = 3².
example : Thin 1 8 := by
  refine ⟨8,3,2,⟨by decide,by decide,by decide,Or.inl rfl⟩,rfl,?_,Or.inl rfl⟩
  rw [Nat.radical_eq_prod_primeFactors]
  decide +kernel

example : HalfTransfer ↔ FixedPowerRadicals := half_transfer_iff_fixed

-- The minus sign needs only prime exponents. The additional tests
-- on the plus side start at the fourth power.
example : HalfTransfer ↔
    (∀ p : ℕ, p.Prime → PowerEstimate Neighbours p) ∧
    ∀ k : ℕ, 2 ≤ k → PowerEstimate (fun x q j => Neighbours x q j ∧ q^j+1 = x) (2^k) :=
  half_transfer_iff_prime_and_dyadic

-- Both signs have the same exact formula, with no asymptotic cutoff.
example {x q j : ℕ} (hq : q.Prime) (ho : 2 < q) (hj : 2 ≤ j)
    (hx : x+1 = q^j ∨ q^j+1 = x) (hr : radical x < q) :
    energy 1 (min x (q^j)) = ↑(content x / Nat.gcd (content x) (j*q^(j-1))) :=
  Neighbours.energy_min ⟨hq,ho,hj,hx⟩ hr

example {x q j : ℕ} (h : Neighbours x q j) (hj : 4 ≤ j) (hr : radical x < q) :
    4*j ≤ q+5 := h.thin_exponent hj hr

-- The strict cutoff j < 2M leaves no tests at M = 1 and just 2, 3 at M = 2.
example : HalfTransferFor (SumsIn (RadicalRange 1)) := by
  rw [half_transfer_iff_in_range (by norm_num)]
  intro j hj hlt
  have h : (2:ℝ) ≤ j := by exact_mod_cast hj
  linarith

example : HalfTransferFor (SumsIn (RadicalRange 2)) ↔
    PowerEstimate (NeighboursIn (RadicalRange 2)) 2 ∧
    PowerEstimate (NeighboursIn (RadicalRange 2)) 3 := by
  rw [half_transfer_iff_in_range (by norm_num)]
  refine ⟨fun h => ⟨h 2 le_rfl (by norm_num),h 3 (by decide) (by norm_num)⟩,?_⟩
  intro h j hj hlt
  have hu : (j:ℝ) < 4 := hlt.trans_le (by norm_num)
  have : j < 4 := by exact_mod_cast hu
  rcases show j = 2 ∨ j = 3 by omega with rfl | rfl
  · exact h.1
  · exact h.2

-- For all triples the corresponding hypothesis is only on consecutive integers.
example (h : UnitBound (fun _ _ => True) (3/2)) :
    HalfTransfer ↔ PowerEstimate Neighbours 2 := by
  simpa only [HalfTransfer,sumsIn_all,neighboursIn_all] using h.half_iff_squares

-- Both possible orientations of the isolated odd prime power.
example : energy 1 8 = 2 := by
  have hn : Neighbours 8 3 2 := ⟨by decide,by decide,by decide,Or.inl rfl⟩
  have hl := hn.layout_of_unit (a := 1) (b := 8) rfl (Or.inl rfl)
  have he := hn.exact (by decide) (by decide) hl (by
    intro p hp
    rw [show Nat.primeFactors 8 = {2} by decide +kernel] at hp
    simp at hp) (by decide +kernel)
  rw [he,show minDigit 8 (powerCoeff 3 2) = 2 by decide +kernel]
  rfl

-- The lower square neighbour at 31 satisfies rad(960) = 30,
-- one below the base. The old logarithmic condition misses this example.
example : energy 960 1 = 32 := by
  have h : Neighbours 960 31 2 := ⟨by decide,by decide,by decide,Or.inl rfl⟩
  have hr : radical (960:ℕ) < 31 := by rw [Nat.radical_eq_prod_primeFactors]; decide +kernel
  have t := h.layout_of_unit (a := 960) (b := 1) rfl (Or.inr rfl)
  rw [h.exact_of_small_radical (by decide) (by decide) t hr,
    show minDigit 960 (powerCoeff 31 2) = 32 by decide +kernel]
  rfl

example : energy 1 (239^2) = ↑(minDigit 57122 (powerCoeff 239 2)) := by
  have h : Neighbours 57122 239 2 := ⟨by norm_num,by decide,by decide,Or.inr rfl⟩
  exact h.energy_min (by rw [Nat.radical_eq_prod_primeFactors]; decide +kernel)

-- The small case just outside rad(x) < q, including its full norm.
example : energy 1 49 = 5 := by
  have he := energy_square_plus_one (by norm_num : Nat.Prime 7) (by decide)
    (by rw [Nat.radical_eq_prod_primeFactors]; decide +kernel)
  refine he.trans ?_
  rw [show content (7^2+1) = 5 by decide +kernel]
  rfl

-- 239² + 1 = 2 · 13⁴ forces a norm of at least 13³, and this is attained.
example : energy 1 57121 = 2197 := by
  have he := energy_square_plus_one (by norm_num : Nat.Prime 239) (by decide)
    (by rw [Nat.radical_eq_prod_primeFactors]; decide +kernel)
  refine he.trans ?_
  rw [show content (239^2+1) = 2197 by decide +kernel]
  rfl

-- The new criterion includes this example beyond the old bound.
example : 2*443 < UniqueFactorizationMonoid.radical (443^2+1 : ℕ) ∧
    energy 1 (443^2) = 125 := by
  have hr : UniqueFactorizationMonoid.radical (443^2+1 : ℕ) = 1570 := by
    rw [Nat.radical_eq_prod_primeFactors]
    decide +kernel
  refine ⟨by rw [hr]; decide,?_⟩
  have he := energy_square_radical (by norm_num : Nat.Prime 443) (by decide) (by rw [hr]; decide)
  rw [he,show content (443^2+1) = 125 by decide +kernel]
  rfl

-- The new radical inequality alone is insufficient at q = 3.
example : UniqueFactorizationMonoid.radical 10 ^ 2 ≤ (20*10 : ℕ) ∧
    content 10 = 1 ∧ energy 1 (3^2) = 2 := by
  refine ⟨by rw [Nat.radical_eq_prod_primeFactors]; decide +kernel,by decide +kernel,?_⟩
  exact energy_prime_pair Nat.prime_three (by decide : Nat.Prime 5) (by decide)

-- E < c^(1/2 + δ/2 + 1/5) outside O(X^(1/8)) sums up to X.
example : ∃ C : ℝ, ∀ X : ℕ,
    ((exceptionalSums (1/5) X).card:ℝ) ≤ C * (X:ℝ)^((1:ℝ)/8) :=
  obstruction_count (by norm_num) (min_lt_of_right_lt (by norm_num)) (by norm_num)

-- The fourth-root bound already improves on the direct radical sum.
example : Summable (obstructionWeight (1/100) (13/50)) :=
  obstruction_summable (by norm_num) (min_lt_of_left_lt (by norm_num))

-- At ε = 1/20 the moving cutoff lowers the threshold from 1/4 to 1/5.
example : ∃ C : ℝ, ∀ X : ℕ,
    ((exceptionalSums (1/20) X).card:ℝ) ≤ C * (X:ℝ)^((21:ℝ)/100) :=
  obstruction_count_refined (by norm_num) (by norm_num) (by norm_num)

example : Summable (obstructionWeight (1/100) (49/200)) :=
  obstruction_summable_refined (by norm_num) (by norm_num)

-- At ε = 1/5 the two-factor argument lowers the threshold to 1/15.
example : ∃ C : ℝ, ∀ X : ℕ,
    ((exceptionalSums (1/5) X).card:ℝ) ≤ C * (X:ℝ)^((1:ℝ)/14) :=
  obstruction_count_refined (by norm_num) (by norm_num) (by norm_num)

open UniqueFactorizationMonoid Real in
example (h : ∀ η : ℝ, 0 < η → ∃ H : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    H ≤ log ↑(a+b : ℕ) → (1-η)*log ↑(a+b : ℕ) ≤ log (radical (a*b*(a+b)) : ℕ)) :
    {c : ℕ | Obstruction (1/100) c}.Finite :=
  finite_obstructions_of_asymptotic_abc h (by norm_num)
