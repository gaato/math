module

public import ArithmeticDerivative.Partial.Rational.Search
public import ArithmeticDerivative.Dynamics.Size

/-!
# Arithmetic differential operators on finitely many primes

Every sum, difference, iterate and composition carries the information
needed for a complete search on any nonzero level.
-/

@[expose] public section
namespace ArithmeticDerivative.PartialQ

open NumberTheory NumberTheory.RationalHeight
open Finset

/-- A rational multiplier invisible to all primes in the support. -/
def Off (s : Finset ℕ) (c : ℚ) : Prop := c ≠ 0 ∧ ∀ p ∈ s, padicValRat p c = 0

theorem Off.mono {s t : Finset ℕ} {c : ℚ} (h : Off s c) (ht : t ⊆ s) : Off t c :=
  ⟨h.1,fun p hp => h.2 p (ht hp)⟩

/-- An executable operator with a quantitative bound and a finite list
of primes controlling equivariance. -/
structure Op where
  run : ℚ → ℚ
  den : ℕ
  coeff : ℕ
  degree : ℕ
  support : Finset ℕ
  primes : PrimeSet support
  estimate : Estimate run den coeff degree
  scale : ∀ {c}, Off support c → ∀ x, run (c*x) = c * run x

namespace Op

instance : CoeFun Op (fun _ => ℚ → ℚ) := ⟨run⟩

def scalar (c : ℚ) : Op where
  run x := c*x
  den := c.den
  coeff := c.num.natAbs
  degree := 0
  support := ∅
  primes := by simp [PrimeSet]
  estimate := scalar_estimate _
  scale := fun _ _ => mul_left_comm ..

def axis (p : ℕ) (hp : p.Prime) : Op where
  run := dp p
  den := p
  coeff := 1
  degree := 1
  support := {p}
  primes := by simpa [PrimeSet]
  estimate := dp_estimate hp
  scale := by
    intro c hc x
    by_cases hx : x = 0
    · rw [hx,mul_zero,(dp_estimate hp).zero,mul_zero]
    have : Fact p.Prime := ⟨hp⟩
    rw [dp_eq hp,dp_eq hp,padicValRat.mul hc.1 hx,hc.2 p (mem_singleton_self _),zero_add]
    ring

def add (F G : Op) : Op where
  run x := F x + G x
  den := F.den*G.den
  coeff := F.coeff*G.den+G.coeff*F.den
  degree := max F.degree G.degree
  support := F.support ∪ G.support
  primes := F.primes.union G.primes
  estimate := F.estimate.add G.estimate
  scale := by
    intro c hc x
    rw [F.scale (hc.mono subset_union_left),G.scale (hc.mono subset_union_right),mul_add]

def neg (F : Op) : Op where
  run x := -(F x)
  den := F.den
  coeff := F.coeff
  degree := F.degree
  support := F.support
  primes := F.primes
  estimate := F.estimate.neg
  scale := by intro c hc x; rw [F.scale hc,mul_neg]

def sub (F G : Op) := F.add G.neg

def comp (G F : Op) : Op where
  run x := G (F x)
  den := F.den*G.den
  coeff := F.coeff*G.coeff*(F.den*(F.coeff+1)+(F.degree+1))^G.degree
  degree := F.degree+G.degree
  support := F.support ∪ G.support
  primes := F.primes.union G.primes
  estimate := G.estimate.comp F.estimate
  scale := by
    intro c hc x
    rw [F.scale (hc.mono subset_union_left),G.scale (hc.mono subset_union_right)]

def iterate (F : Op) : ℕ → Op
  | 0 => scalar 1
  | n+1 => F.comp (F.iterate n)

@[simp] theorem iterate_apply (F : Op) (n : ℕ) (x : ℚ) : F.iterate n x = F.run^[n] x := by
  induction n with
  | zero => exact one_mul x
  | succ n ih =>
    rw [iterate,Function.iterate_succ_apply',← ih]
    rfl

@[simp] theorem iterate_degree (F : Op) (n : ℕ) : (F.iterate n).degree = n*F.degree := by
  induction n with
  | zero => simp [iterate,scalar]
  | succ n ih => simp [iterate,comp,ih,Nat.succ_mul]

def solve (F : Op) (a : ℚ) := search F.run F.den F.coeff F.degree a

theorem mem_solve (F : Op) {a x : ℚ} (ha : a ≠ 0) :
    x ∈ F.solve a ↔ F x = a := F.estimate.mem_search ha

theorem uniform (F : Op) {a : ℚ} (ha : a ≠ 0) :
    Set.Finite {x : ℚ | ∃ j : ℤ, j ≠ 1 ∧ F x = a*x^j} := F.estimate.uniform_finite ha

theorem finite (F : Op) {a : ℚ} (ha : a ≠ 0) :
    Set.Finite {x : ℚ | F x = a} := F.estimate.fiber_finite ha

end Op

/-- A finite rational linear combination. -/
def sumRule (s : Finset ℕ) (w : ℕ → ℚ) (x : ℚ) := ∑ p ∈ s, w p * dp p x

theorem sum_operator {s : Finset ℕ} (hs : PrimeSet s) (w : ℕ → ℚ) :
    ∃ F : Op, F.run = sumRule s w ∧ F.support = s ∧ F.degree ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Op.scalar 0,by funext x; simp [Op.scalar,sumRule],rfl,Nat.zero_le _⟩
  | @insert p s hp ih =>
    have hp' := hs p (mem_insert_self ..)
    obtain ⟨G,he,hg,hg'⟩ := ih (fun q hq => hs q (mem_insert_of_mem hq))
    refine ⟨((Op.scalar (w p)).comp (Op.axis p hp')).add G,?_,?_,?_⟩
    · funext x
      change w p * dp p x + G.run x = _
      rw [he,sumRule,sumRule,sum_insert hp]
    · simp [Op.add,Op.comp,Op.axis,Op.scalar,hg]
    simp [Op.add,Op.comp,Op.axis,Op.scalar,hg']

theorem sum_weighted {s : Finset ℕ} (hs : PrimeSet s) {w : ℕ → ℤ}
    (hw : ∀ p, p.Prime → p ∉ s → w p = 0) :
    sumRule s (fun p => w p) = Weighted.D w := by
  funext x
  rw [sumRule,Weighted.D,Weighted.L_expand hs (fun p hp => hw p (Weighted.prime_mem hp)),mul_sum]
  exact sum_congr rfl fun p hp => by rw [dp_eq (hs p hp)]; ring

theorem weighted_operator {w : ℕ → ℤ} (hw : Set.Finite {p : ℕ | p.Prime ∧ w p ≠ 0}) :
    ∃ F : Op, F.run = Weighted.D w ∧ F.degree ≤ 1 := by
  classical
  have hs : PrimeSet hw.toFinset := fun p hp => ((hw.mem_toFinset).mp hp).1
  obtain ⟨F,he,_,hd⟩ := sum_operator hs (fun p => w p)
  exact ⟨F,he.trans (sum_weighted hs (fun p hp hn => by
    by_contra hv; exact hn (hw.mem_toFinset.mpr ⟨hp,hv⟩))),hd⟩

theorem weighted_uniform {w : ℕ → ℤ} (hw : Set.Finite {p : ℕ | p.Prime ∧ w p ≠ 0})
    {a : ℚ} (ha : a ≠ 0) :
    Set.Finite {x : ℚ | ∃ j : ℤ, j ≠ 1 ∧ Weighted.D w x = a*x^j} := by
  obtain ⟨F,he,_⟩ := weighted_operator hw
  rw [← he]
  exact F.uniform ha

end ArithmeticDerivative.PartialQ
