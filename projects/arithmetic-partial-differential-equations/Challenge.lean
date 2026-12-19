module

public import Mathlib.Topology.Instances.Rat
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Polynomial equations in arithmetic partial derivatives on the rationals

Take rational scalar maps and partial derivatives, and close under sums,
differences and composition. Group the terms of each polynomial equation
in the resulting outputs by total degree. All but finitely many solutions
must annihilate every homogeneous part separately. One nonzero solution
of those separated equations gives a dense set of rational solutions.

The last two theorems reduce integer polynomial solvability to density.
One uses only first derivatives with a prime per variable. The other
uses iterated operators at just 3 and 5. Neither assumes an external
undecidability theorem.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.HigherOperators

open Finset

def partialD (p : ℕ) (x : ℚ) : ℚ :=
  x * ((x.num.natAbs.factorization p : ℚ) - x.den.factorization p) / p

/-- Generators and operations for the arithmetic differential operators. -/
inductive BuiltOn (S : Set ℕ) : (ℚ → ℚ) → Prop where
  | scalar (a : ℚ) : BuiltOn S (fun x => a*x)
  | axis (p : ℕ) (hp : p.Prime) (hs : p ∈ S) : BuiltOn S (partialD p)
  | add {f g} : BuiltOn S f → BuiltOn S g → BuiltOn S (fun x => f x + g x)
  | sub {f g} : BuiltOn S f → BuiltOn S g → BuiltOn S (fun x => f x - g x)
  | comp {f g} : BuiltOn S f → BuiltOn S g → BuiltOn S (fun x => f (g x))

abbrev Built := BuiltOn Set.univ

/-- Evaluation of a homogeneous polynomial of degree k in operator outputs.
The identity is a scalar map, so x can also occur among the variables. -/
inductive HomOn (S : Set ℕ) : ℕ → (ℚ → ℚ) → Prop where
  | zero (k : ℕ) : HomOn S k (fun _ => 0)
  | const (a : ℚ) : HomOn S 0 (fun _ => a)
  | op {f} : BuiltOn S f → HomOn S 1 f
  | add {k f g} : HomOn S k f → HomOn S k g → HomOn S k (fun x => f x + g x)
  | mul {j k f g} : HomOn S j f → HomOn S k g → HomOn S (j+k) (fun x => f x * g x)

abbrev Hom := HomOn Set.univ

def Solutions (I J : Finset ℕ) (f : ℕ → ℕ → ℚ → ℚ) :=
  {x : ℚ | ∀ i ∈ I, ∑ j ∈ J, f i j x = 0}

def Separated (I J : Finset ℕ) (f : ℕ → ℕ → ℚ → ℚ) :=
  {x : ℚ | ∀ i ∈ I, ∀ j ∈ J, f i j x = 0}

/-- Integer polynomial expressions. Negative coefficients are allowed. -/
inductive Expr (k : ℕ) where
  | lit : ℤ → Expr k
  | var : Fin k → Expr k
  | add : Expr k → Expr k → Expr k
  | mul : Expr k → Expr k → Expr k

namespace Expr
variable {k : ℕ}

def value (z : Fin k → ℤ) : Expr k → ℤ
  | lit c => c
  | var i => z i
  | add f g => f.value z + g.value z
  | mul f g => f.value z * g.value z

def deg : Expr k → ℕ
  | lit _ => 0
  | var _ => 1
  | add f g => max f.deg g.deg
  | mul f g => f.deg + g.deg

/-- Homogenize with x and replace the i-th variable by pᵢ D_{pᵢ}(x). -/
def form (p : Fin k → ℕ) : Expr k → ℚ → ℚ
  | lit c, _ => c
  | var i, x => p i * partialD (p i) x
  | add f g, x => f.form p x * x ^ (max f.deg g.deg - f.deg) +
      g.form p x * x ^ (max f.deg g.deg - g.deg)
  | mul f g, x => f.form p x * g.form p x

/-- One extra factor of x makes zero a solution even for constant inputs. -/
def equation (p : Fin k → ℕ) (f : Expr k) (x : ℚ) : ℚ := f.form p x * x

end Expr

/-- Only finitely many solutions require cancellation between degrees. -/
theorem exceptionalFinite (I J : Finset ℕ) (f : ℕ → ℕ → ℚ → ℚ)
    (hf : ∀ i ∈ I, ∀ j ∈ J, Hom j (f i j)) :
    (Solutions I J f \ Separated I J f).Finite := by
  sorry

/-- The solution set is dense precisely when the separated equations have
a nonzero solution. Otherwise it is finite. -/
theorem classification (I J : Finset ℕ) (f : ℕ → ℕ → ℚ → ℚ)
    (hf : ∀ i ∈ I, ∀ j ∈ J, Hom j (f i j)) :
    (Dense (Solutions I J f) ↔ ∃ x : ℚ, x ≠ 0 ∧ x ∈ Separated I J f) ∧
    ((Solutions I J f).Finite ∨ Dense (Solutions I J f)) := by
  sorry

/-- An integer polynomial has an integral zero exactly when its associated
first-order homogeneous equation is dense. Otherwise the sole solution is 0.
This is the reduction itself, with no undecidability theorem as a premise. -/
theorem integerTest {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime)
    (hi : Function.Injective p) (f : Expr k) :
    Hom (f.deg + 1) (f.equation p) ∧
    (Dense {x : ℚ | f.equation p x = 0} ↔ ∃ z : Fin k → ℤ, f.value z = 0) ∧
    ({x : ℚ | f.equation p x = 0} = {0} ↔ ¬∃ z : Fin k → ℤ, f.value z = 0) := by
  sorry

/-- Iterate the same first-order operator, using only the prime 3. -/
def walk (i : ℕ) : ℚ → ℚ :=
  (fun x : ℚ => x + 6*partialD 3 x)^[i]

/-- A pair of homogeneous expressions representing a ratio. All operations
below use polynomial expressions alone. -/
structure Pair where
  num : ℚ → ℚ
  den : ℚ → ℚ

namespace Pair

def lit (a : ℤ) : Pair := ⟨fun _ => a, fun _ => 1⟩

def add (a b : Pair) : Pair where
  num x := a.num x * b.den x + b.num x * a.den x
  den x := a.den x * b.den x

def mul (a b : Pair) : Pair where
  num x := a.num x * b.num x
  den x := a.den x * b.den x

def readAt (i : ℕ) : Pair := ⟨fun x => 5 * partialD 5 (walk i x), walk i⟩

/-- Consecutive increments of the 5-adic valuation are nonnegative.
Their difference can represent an arbitrary integer. -/
def digit (i : ℕ) : Pair :=
  ((lit 2).mul (readAt (2*i+1))).add
    ((lit (-1)).mul ((readAt (2*i)).add (readAt (2*i+2))))

end Pair

def Expr.encode {k : ℕ} : Expr k → Pair
  | lit a => Pair.lit a
  | var i => Pair.digit i
  | add f g => f.encode.add g.encode
  | mul f g => f.encode.mul g.encode

/-- Degree of both entries of the encoded pair before multiplying by x. -/
def Expr.encodingDegree {k : ℕ} : Expr k → ℕ
  | lit _ => 0
  | var _ => 3
  | add f g | mul f g => f.encodingDegree + g.encodingDegree

def Expr.atTwoPrimes {k : ℕ} (f : Expr k) (x : ℚ) : ℚ := f.encode.num x * x

/-- Two fixed primes suffice if the order may grow with the input.
The construction uses only linear combinations, products, D₃ and D₅. -/
theorem twoPrimeTest {k : ℕ} (f : Expr k) :
    HomOn {3, 5} (f.encodingDegree + 1) f.atTwoPrimes ∧
    (Dense {x : ℚ | f.atTwoPrimes x = 0} ↔ ∃ z : Fin k → ℤ, f.value z = 0) ∧
    ({x : ℚ | f.atTwoPrimes x = 0} = {0} ↔ ¬∃ z : Fin k → ℤ, f.value z = 0) := by
  sorry

end ArithmeticDerivative.HigherOperators
