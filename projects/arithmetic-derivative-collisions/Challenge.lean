module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Growth rates at collisions of generalized arithmetic derivatives

A collision is a pair of distinct positive integers with the same derivative.
Let D be a nonzero integer-valued function on the natural numbers satisfying
D(xy) = y D(x) + x D(y). Which limiting values of R(n) = D(n) / (n log n)
can occur at both inputs of a collision as their ratio tends to one?
Every finite limiting value survives. The theorem `collisionRates` identifies
the interval and allows a different prescribed divisor at every step.
The gap equals the gcd of the inputs and divides their common output.

The theorem `localRealization` locates the reduced input n in every
sufficiently large interval of fixed positive relative width.
The theorem `uniformRealization` chooses one n before the target rate
is known, for a bounded set of nonnegative targets when D takes a
positive value. Changing the sign of D gives the nonpositive version.

The theorem `ratioCount` gives the exact number of ratios needed for any
set of targets when the output bound uses absolute value.

## Why the primes determine the interval

For n > 1 the product rule makes R(n) a weighted average of the rates
at the prime factors of n.
Each occurrence of a prime p contributes weight log p / log n.
Thus every limiting rate lies in the smallest closed interval containing
the prime rates. For the ordinary derivative this is [0, 1/(2 log 2)].
Every power of 2 greater than one attains the upper endpoint.

## Choosing the ratio

Write L(x) = D(x)/x for positive x. The product rule gives complete
additivity, L(xy) = L(x) + L(y). For positive integers n and c,

    D(cn) = D(c(n+1))  ↔  L(c) = D(n) − D(n+1).

Here n determines the ratio 1 + 1/n, while c is the gap. For the ordinary
derivative the drop from D(4) to D(5) is 4 − 1 = 3. Since L(64) = 3,
the choice n = 4 and c = 64 gives D(256) = D(320) = 1024.

## Choosing the gap by residues

To approach a positive rate R(t), put A = D(t) > 0. The key identity
is L(x^x) = D(x). Among the large drops constructed below, one residue
modulo A recurs infinitely often. Choose an index x in that class and set

    w = x^x · ((x+1)^(x+1))^(A−1).

Then L(w) = D(x) − D(x+1) + A D(x+1) has the required residue.
For any prescribed positive divisor m and integer j ≥ 0, take

    c = w · (m^m)^A · (t^t)^j.

Now L(c) = L(w) + A D(m) + j A. The middle factor makes c divisible
by m while preserving the residue. Increasing j by one adds exactly A
to L(c). We can therefore match every sufficiently large drop
Δ = D(n) − D(n+1) in that class.

## Why the rates agree

Each step in j adds t log t to log c. With w, m and t fixed we have
log c = Δ / R(t) + O(1).
It remains to find large drops. Starting with 1 < u < v for which
L(u) > max(0, L(v)), we compare a multiple of a high power of u with
a slightly larger multiple of a power of v. Taking the steepest decline
of max(0, D) between them gives arbitrarily large n with D(n) > 0 where
Δ dominates both L(n) and log(n+1) by arbitrarily large factors. Thus

    R(cn) = (Δ + L(n)) / (log c + log n) → R(t).

The other input has the same derivative and its ratio to the first tends
to one, so its rate has the same limit. Meanwhile the common value divided
by the larger input is n (Δ + L(n)) / (n+1), which grows without bound.

The integer t can be composite. Varying the exponents in a product of
two prime powers lets us approximate intermediate rates. Changing the sign
of D handles negative rates. If the interval contains zero, we can take
nonzero rates approaching zero and choose a larger drop at each step.

## From one subsequence to every large scale

A single recurring residue suffices for a sequence. To locate n in
a prescribed interval, prepare one seed for every residue that occurs.
The largest of finitely many thresholds works for all of them. To make
one n work for a bounded set of nonnegative targets, take its closure.
It is compact and stays in the nonnegative part of the prime interval.
Cover it by finitely many balls of radius ε/2 centered at attainable
positive rates. Take
the largest threshold again. Only the multiplier c depends on which
target is requested.
-/

public section
namespace CollisionNote
open Filter Topology

/-- **Which growth rates survive a collision?** The ordinary arithmetic
derivative has `D(p) = 1` at every prime and `D(256) = D(320) = 1024`.
At `256 = 2^8` the rate `R(n) = D(n) / (n log n)` attains its maximum
`1/(2 log 2)`. Can both rates approach this maximum as the input ratio
tends to one?

Yes. For any nonzero integer-valued function satisfying the product rule,
take pairs `1 < a < b` with `D(a) = D(b)`, `a → ∞` and `b/a → 1`.
The possible common limits of `R(a)` and `R(b)` fill the closed interval
spanned by the prime rates, which may be unbounded on either side.
At step i the gap equals gcd(a,b), divides the common output and
is divisible by any prescribed positive m(i). For instance, choosing
m(i) = i! makes each fixed positive integer divide every sufficiently
late gap. We still have |D(a)| / b → ∞, even at a limiting rate of zero.

**Construction.** Set `L(x) = D(x)/x`. The pair `cn, c(n+1)` collides
exactly when `L(c) = D(n) − D(n+1)`. For instance, `L(64) = D(4) − D(5) = 3`
in the example above. Since `L(xy) = L(x) + L(y)`, multiplying `c` by
`t^t` adds `D(t)` to `L(c)`. For `D(t) > 0` we first match the drop
modulo `D(t)`. If the drop is large enough, we can then reach it exactly
by repeating this multiplication. -/
theorem collisionRates (d : ℕ → ℤ)
    (h : ∀ m n : ℕ, d (m * n) = d m * n + m * d n)
    (hne : d ≠ 0) (m : ℕ → ℕ) (hm : ∀ i, 0 < m i) (r : ℝ) :
    let R := fun n : ℕ => (d n : ℝ) / n / Real.log n
    (∃ a b : ℕ → ℕ,
       (∀ i, 1 < a i ∧ a i < b i ∧ m i ∣ b i - a i ∧
         Nat.gcd (a i) (b i) = b i - a i ∧ (↑(b i - a i) : ℤ) ∣ d (a i) ∧
         d (a i) = d (b i)) ∧
       Tendsto a atTop atTop ∧
       Tendsto (fun i => (b i : ℝ) / a i) atTop (𝓝 1) ∧
       Tendsto (fun i => |(d (a i) : ℝ)| / b i) atTop atTop ∧
       Tendsto (fun i => R (a i)) atTop (𝓝 r) ∧
       Tendsto (fun i => R (b i)) atTop (𝓝 r)) ↔
    (∀ l : ℝ, (∀ p : ℕ, p.Prime → l ≤ R p) → l ≤ r) ∧
    (∀ u : ℝ, (∀ p : ℕ, p.Prime → R p ≤ u) → r ≤ u) :=
  by sorry

/-- **Local realization.** For any tolerance ε and positive divisor m,
every sufficiently large window contains a reduced input n that works.
For S > 0 the window is X < n < X + X/S. It constrains n, not the
magnitude of the gap c or of the actual inputs cn and c(n+1). -/
theorem localRealization (d : ℕ → ℤ)
    (h : ∀ m n : ℕ, d (m * n) = d m * n + m * d n)
    (hne : d ≠ 0) (r : ℝ) :
    let R := fun n : ℕ => (d n : ℝ) / n / Real.log n
    (∀ m K S : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε →
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∃ n c : ℕ, X < n ∧ S * (n - X) < X ∧
        K + 1 < n ∧ 0 < c ∧ m ∣ c ∧ (c : ℤ) ∣ d (c * n) ∧
        d (c * n) = d (c * (n + 1)) ∧
        (K : ℤ) * ↑(c * (n + 1)) < |d (c * n)| ∧
        |R (c * n) - r| < ε ∧ |R (c * (n + 1)) - r| < ε) ↔
    (∀ l : ℝ, (∀ p : ℕ, p.Prime → l ≤ R p) → l ≤ r) ∧
    (∀ u : ℝ, (∀ p : ℕ, p.Prime → R p ≤ u) → r ≤ u) :=
  by sorry

/-- **One ratio for a bounded set of rates.** Suppose d takes a
positive value. Fix a bounded set I of nonnegative rates in the prime
interval. In every sufficiently large window, one n works for all
r in I at the given precision. Only c may depend on r, so all pairs
have the same ratio (n+1)/n. Their common outputs are positive. -/
theorem uniformRealization (d : ℕ → ℤ)
    (h : ∀ m n : ℕ, d (m * n) = d m * n + m * d n)
    (p : ℕ) (ha : 0 < d p)
    (m K S : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε)
    (I : Set ℝ) (hI : ∃ B : ℝ, ∀ r ∈ I, |r| ≤ B) (h0 : ∀ r ∈ I, 0 ≤ r) :
    let R := fun n : ℕ => (d n : ℝ) / n / Real.log n
    (∀ r ∈ I,
      (∀ l : ℝ, (∀ q : ℕ, q.Prime → l ≤ R q) → l ≤ r) ∧
      (∀ u : ℝ, (∀ q : ℕ, q.Prime → R q ≤ u) → r ≤ u)) →
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∃ n : ℕ,
      X < n ∧ S * (n - X) < X ∧ K + 1 < n ∧
      ∀ r ∈ I, ∃ c : ℕ, 0 < c ∧ m ∣ c ∧ (c : ℤ) ∣ d (c * n) ∧
        d (c * n) = d (c * (n + 1)) ∧
        (K : ℤ) * ↑(c * (n + 1)) < d (c * n) ∧
        |R (c * n) - r| < ε ∧ |R (c * (n + 1)) - r| < ε :=
  by sorry

/-- **How many ratios are needed?** Pick at most k reduced inputs before
the target is known. An unused slot places no constraint on the window.
The empty set needs none. A bounded nonempty subset of the prime interval
needs one if it has only one weak sign and two if it meets both signs.
No finite number suffices for an unbounded set. -/
theorem ratioCount (d : ℕ → ℤ)
    (h : ∀ m n : ℕ, d (m * n) = d m * n + m * d n)
    (hne : d ≠ 0) (I : Set ℝ) (k : ℕ) :
    let R := fun n : ℕ => (d n : ℝ) / n / Real.log n
    (∀ m K S : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε →
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∃ N : Fin k → ℕ,
        ∀ r ∈ I, ∃ i : Fin k,
          let n := N i
          X < n ∧ S * (n - X) < X ∧ ∃ c : ℕ,
            K + 1 < n ∧ 0 < c ∧ m ∣ c ∧ (c : ℤ) ∣ d (c * n) ∧
            d (c * n) = d (c * (n + 1)) ∧
            (K : ℤ) * ↑(c * (n + 1)) < |d (c * n)| ∧
            |R (c * n) - r| < ε ∧ |R (c * (n + 1)) - r| < ε) ↔
    (∀ r ∈ I,
      (∀ l : ℝ, (∀ p : ℕ, p.Prime → l ≤ R p) → l ≤ r) ∧
      (∀ u : ℝ, (∀ p : ℕ, p.Prime → R p ≤ u) → r ≤ u)) ∧
    (∃ B : ℝ, ∀ r ∈ I, |r| ≤ B) ∧
    (k = 0 → I = ∅) ∧
    (k = 1 → (∀ r ∈ I, 0 ≤ r) ∨ (∀ r ∈ I, r ≤ 0)) := by
  sorry

end CollisionNote
