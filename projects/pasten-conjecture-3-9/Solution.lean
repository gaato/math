module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Log
import ArithmeticDerivative.Pasten.PrimePairs
import ArithmeticDerivative.Pasten.FixedPowers
import ArithmeticDerivative.Pasten.ExceptionalSums

/-!
# Small nondegenerate arithmetic derivatives on one primitive sum

For a+b=c, the derivative must respect this one sum and have nonzero
Wronskian. The norm is the largest absolute prime weight.
The transfer bounds take a radical estimate on the single triple as input.
The abc corollary takes the full bound as a hypothesis. The equivalence spells out
what suffices to obtain the half loss for all admissible triples.
We determine the minimum on imbalanced prime powers and bound
the number of sums at which half transfer could fail.
The last theorem is a finite minimum and asserts no infinitude of prime pairs.
-/

@[expose] public section
noncomputable section
namespace PastenBounds

open Real UniqueFactorizationMonoid

def D (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ n.primeFactors, (↑(n.factorization p * (n / p)) : ℤ) * f p

def Good (a b : ℕ) (f : ℕ → ℤ) : Prop :=
  D f a + D f b = D f (a+b) ∧ (a:ℤ)*D f b - b*D f a ≠ 0

/-- Exclude permutations of (1,N,q) for a prime q. -/
def Allowed (a b : ℕ) : Prop :=
  a = 1 ∨ b = 1 → ¬a.Prime ∧ ¬b.Prime ∧ ¬(a+b).Prime

def Witness (a b : ℕ) (s : ℝ) : Prop :=
  ∃ f : ℕ → ℤ, Good a b f ∧ (∀ p ∉ (a*b*(a+b)).primeFactors, f p = 0) ∧
    ∀ p, |(f p:ℝ)| < (↑(a+b : ℕ):ℝ) ^ s

/-- An asymptotic abc hypothesis on all primitive sums.
The threshold can depend on the loss η but must work for every pair a, b. -/
def AbcRadical : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    C ≤ log ↑(a+b : ℕ) →
      (1-η)*log ↑(a+b : ℕ) ≤ log (radical (a*b*(a+b)) : ℕ)

/-- One of x and q^j is the successor of the other. -/
def Adjacent (x q j : ℕ) : Prop :=
  q.Prime ∧ 2 < q ∧ 2 ≤ j ∧ (x+1 = q^j ∨ q^j+1 = x)

/-- A unit summand, an odd prime power, and a neighbour with small radical. -/
def ExceptionalPower (a b : ℕ) : Prop :=
  ∃ x q j : ℕ, Adjacent x q j ∧ max x (q^j) = a+b ∧ radical x < q ∧
    (a = 1 ∨ b = 1)

/-- The half-loss assertion for all admissible triples, with no exclusions
beyond Pasten's. The threshold must work simultaneously for all δ ≥ 0. -/
def UniformHalf : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    Allowed a b → C ≤ log ↑(a+b : ℕ) → ∀ δ : ℝ, 0 ≤ δ →
    (1-δ)*log ↑(a+b : ℕ) ≤ log (radical (a*b*(a+b)) : ℕ) →
    Witness a b (1/2+δ/2+ε)

/-- The threshold here may depend on the fixed exponent j as well as ε. -/
def PowerRadicals : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ x q : ℕ,
    Adjacent x q j → Q ≤ q → (q:ℝ)^(1-ε) ≤ ↑(radical x : ℕ)

/-- Least positive weight at q compatible with the equation at x.
The gcd runs over all prime divisors of x. -/
def forcedWeight (x q j : ℕ) : ℕ :=
  let g := (x.primeFactors.gcd fun p => (↑(x.factorization p * (x / p)) : ℤ)).natAbs
  g / Nat.gcd g (j*q^(j-1))

/-- Count the sum c just once, even if several decompositions or
choices of δ violate the bound. -/
def Fails (ε : ℝ) (c : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ Allowed a b ∧ a+b = c ∧
    ∃ δ : ℝ, 0 ≤ δ ∧ (1-δ)*log c ≤ log (radical (a*b*c) : ℕ) ∧
      ¬ Witness a b (1/2+δ/2+ε)

open scoped Classical in
def failures (ε : ℝ) (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (Fails ε)

open ArithmeticDerivative.Pasten

/-- The threshold depends only on ε. Even δ can vary from one triple to the next.
For c ≤ rad(abc)^M with 1 < M < 2 take δ = 1 - 1/M.
The proof uses counting and the stated inequality for this triple.
At δ = 0 this gives exponent 1/2+ε whenever rad(abc) ≥ c. -/
theorem transfer (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → Allowed a b →
      C ≤ log ↑(a+b : ℕ) → ∀ δ : ℝ, 0 ≤ δ →
      (1-δ)*log ↑(a+b : ℕ) ≤ log (radical (a*b*(a+b)) : ℕ) →
      Witness a b (1/2+δ+ε) := by
  obtain ⟨C, hC⟩ := ArithmeticDerivative.Pasten.transfer ε hε
  refine ⟨C, fun a b ha hb hab h hc δ hδ hr => ?_⟩
  obtain ⟨f, had, hw, hs, hf⟩ := hC a b ha hb hab h hc δ hδ hr
  exact ⟨f, ⟨had, hw⟩, hs, hf⟩

/-- The counting argument halves the loss outside ExceptionalPower.
This covers every admissible triple with a > 1 and b > 1. -/
theorem halfTransfer (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → Allowed a b →
      ¬ ExceptionalPower a b → C ≤ log ↑(a+b : ℕ) → ∀ δ : ℝ, 0 ≤ δ →
      (1-δ)*log ↑(a+b : ℕ) ≤ log (radical (a*b*(a+b)) : ℕ) →
      Witness a b (1/2+δ/2+ε) := by
  refine ⟨threshold (ε/2),fun a b ha hb hab h hx hc δ hδ hr => ?_⟩
  exact (energy_lt_iff ha hb).mp (half_transfer ha hb hab h hx hδ hε hc hr)

/-- An exact criterion for removing the remaining exception.
Neither implication assumes abc. -/
theorem halfTransferIff : UniformHalf ↔ PowerRadicals := by
  change UniformHalf ↔ FixedPowerRadicals
  rw [← half_transfer_iff_fixed]
  constructor
  · intro h ε hε
    obtain ⟨C,hC⟩ := h ε hε
    refine ⟨C,fun a b ha hb hab h hc δ hδ hr => ?_⟩
    exact (energy_lt_iff ha hb).mpr (hC a b ha hb hab h hc δ hδ hr)
  · intro h ε hε
    obtain ⟨C,hC⟩ := h ε hε
    refine ⟨C,fun a b ha hb hab h hc δ hδ hr => ?_⟩
    exact (energy_lt_iff ha hb).mp (hC a b ha hb hab h hc δ hδ hr)

/-- For the imbalanced prime powers that could obstruct half transfer,
the divisibility lower bound is attained. Nat.log 2 rounds down. The unit
comes first since exchanging summands only negates the Wronskian. -/
theorem powerMinimum (x q j : ℕ) (hn : Adjacent x q j)
    (hbig : 8 * Nat.log 2 (max x (q^j)) * radical x ≤ q) (B : ℕ) :
    (∃ f : ℕ → ℤ, (∀ r, (f r).natAbs ≤ B) ∧ Good 1 (min x (q^j)) f) ↔
      forcedWeight x q j ≤ B := by
  change Neighbours x q j at hn
  have he : max x (q^j) = 1 + min x (q^j) := by have := hn.2.2.2; omega
  have hp : 0 < min x (q^j) := lt_min (by have := hn.one_lt; omega) (pow_pos hn.1.pos _)
  have t := hn.layout_of_unit he (Or.inl rfl)
  rw [he] at hbig
  change Small 1 (min x (q^j)) B ↔ _
  rw [← energy_le_iff,hn.exact_of_imbalance one_pos hp t hbig]
  exact WithTop.coe_le_coe

/-- Count over all decompositions and all radical losses at once.
For every fixed ε > 0, any s > 1/4 works. The second bound improves
this for ε > 1/8. The proof uses no abc estimate. -/
theorem exceptionalCount (ε s : ℝ) (hε : 0 < ε)
    (hs : min (1/4) (1/2-2*ε) < s) (hs' : 0 ≤ s) :
    ∃ C : ℝ, ∀ X : ℕ, ((failures ε X).card:ℝ) ≤ C * (X:ℝ)^s := by
  classical
  obtain ⟨C,hC⟩ := obstruction_count hε hs hs'
  refine ⟨C,fun X => le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hC X)⟩
  intro c hc
  obtain ⟨hm,a,b,ha,hb,hab,h,he,δ,hδ,hr,hf⟩ := Finset.mem_filter.mp hc
  refine Finset.mem_filter.mpr ⟨hm,a,b,ha,hb,hab,h,he,δ,hδ,hr,fun hv => hf ?_⟩
  subst c
  exact (energy_lt_iff ha hb).mp hv

/-- Assuming the asymptotic abc bound, Pasten's small derivatives exist
with any exponent above one half. The abc bound is an explicit premise. -/
theorem abcSmallWeights (habc : AbcRadical) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → Allowed a b →
      C ≤ log ↑(a+b : ℕ) → Witness a b (1/2+ε) := by
  obtain ⟨C, hC⟩ := PastenBounds.transfer (ε/2) (half_pos hε)
  obtain ⟨H, hH⟩ := habc (ε/2) (half_pos hε)
  refine ⟨max C H, fun a b ha hb hcop hallowed hc => ?_⟩
  obtain ⟨hc₁, hc₂⟩ := max_le_iff.mp hc
  have hr := hH a b ha hb hcop hc₂
  have hw := hC a b ha hb hcop hallowed hc₁ (ε/2) (half_pos hε).le hr
  rwa [add_assoc, add_halves] at hw

/-- Exact optimal norm on 1+p²=2q with both p and q prime. -/
theorem pairMinimum (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (he : 1+p^2 = 2*q) (B : ℕ) :
    (∃ f : ℕ → ℤ, (∀ r, (f r).natAbs ≤ B) ∧ Good 1 (p^2) f) ↔ (p+1)/2 ≤ B := by
  change Small 1 (p^2) B ↔ _
  rw [← energy_le_iff, energy_prime_pair hp hq he]
  exact WithTop.coe_le_coe

end PastenBounds
