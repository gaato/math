module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Proof.CollisionRates.Ratios

/-!
# Reading the proofs

The four named results follow the order of `Challenge.lean`.

## The shared construction

Paths below are relative to `Proof/`.
In `Collisions/Slopes.lean`, `LeibnizZ.gap_iff` says that the outputs
at c*n and c*(n+1) agree precisely when d(c)/c equals Δ = d(n) − d(n+1).
In `Collisions/Steps.lean`, `steep_windows` finds large drops by comparing
nearby multiples of two powers. For p with d(p) > 0, `fixed_seed` selects
a residue modulo d(p) with arbitrarily good drops. Then `integral_gap`
matches a drop in that class by scaling the seed by powers of p^p.
The factor (m^m)^(d p) makes m divide the gap while preserving the residue.

## The limiting-rate theorem

In `CollisionRates/`, `rate_mem` and `spectrum_closed` put every finite
limit in the interval. For the converse, follow these four steps.

1. `Spectrum.lean` — `approx_positive` approximates a nonnegative target
   by a rate R(p) > 0 if d takes a positive value. Here p may be composite.
2. `Drops.lean` — `SteepDrop.good` turns the bound by an integer power into
   the estimate T log(n+1) < Δ.
3. `Gaps.lean` — `geometric_collisions` uses `from_seed` and `rate_control`
   to approximate R(p) at both inputs.
4. `Limits.lean` — `positive_hit` uses half the tolerance for each approximation.
   In `variable_gap_iff`, `choose_sign` handles signs, including a zero target.
   At step i the divisor is m(i), the error is below 1/(i+1), and
   |d(a)|/b exceeds i. Consecutive reduced inputs give the gcd identity.

## Local and uniform realization

`Windows.lean` moves from multiples of powers to short relative windows
and prepares a seed for each attainable residue. In `Coverage.lean`,
`compact_same_drop` takes a finite subcover before selecting the drop.
In `Ratios.lean`, `bounded_coverage` applies this construction to the
compact closure and restricts the positive hits to the original set.
-/

public section
namespace CollisionNote
open Filter Topology

/-- The common finite limits of normalized derivatives on close pairs with equal
outputs are precisely the closed interval spanned by the rates at primes.
Each gap is the gcd of the inputs, divides the output and is a multiple
of the prescribed positive integer at that step. -/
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
  ArithmeticDerivative.Collision.LeibnizZ.variable_gap_iff h hne hm r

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
    (∀ u : ℝ, (∀ p : ℕ, p.Prime → R p ≤ u) → r ≤ u) := by
  let hd : ArithmeticDerivative.Collision.LeibnizZ d := h
  refine Iff.trans ?_ (hd.collision_iff hne r)
  constructor
  · intro H m K S hm ε hε
    obtain ⟨X₀, HX⟩ := H m K S hm ε hε
    refine ⟨X₀, fun X hX => ?_⟩
    obtain ⟨n, c, hn, hs, hi, hc, hm', hv, he, hg, hl, hr⟩ := HX X hX
    exact ⟨n, c, hn, hs, ⟨hi, hc, hm', hv, he, hg, hl, hr⟩⟩
  · intro H m K S hm ε hε
    obtain ⟨X₀, HX⟩ := H m K S hm ε hε
    refine ⟨X₀, fun X hX => ?_⟩
    obtain ⟨n, c, hn, hs, g⟩ := HX X hX
    exact ⟨n, c, hn, hs, g.index, g.gap, g.multiple, g.divides,
      g.equal, g.large, g.left, g.right⟩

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
        |R (c * n) - r| < ε ∧ |R (c * (n + 1)) - r| < ε := by
  intro R hs
  let hd : ArithmeticDerivative.Collision.LeibnizZ d := h
  have hp : 0 < p := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact (ne_of_gt ha) hd.zero
  obtain ⟨X₀, HX⟩ := hd.bounded_coverage hp ha hm K S hε hI (fun _ hr => hs _ hr) h0
  refine ⟨max X₀ (K + 1), fun X hX => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hX
  obtain ⟨n, hn, hw, hall⟩ := HX X h₁
  refine ⟨n, hn, hw, h₂.trans_lt hn, fun r hr => ?_⟩
  obtain ⟨c, g, hpos⟩ := hall r hr
  have hg := g.large
  rw [abs_of_pos hpos] at hg
  exact ⟨c, g.gap, g.multiple, g.divides, g.equal, hg, g.left, g.right⟩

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
  intro R
  let hd : ArithmeticDerivative.Collision.LeibnizZ d := h
  refine Iff.trans ?_ (hd.covers_iff hne I k)
  constructor
  · intro H m K S hm ε hε
    obtain ⟨X₀, HX⟩ := H m K S hm ε hε
    refine ⟨X₀, fun X hX => ?_⟩
    obtain ⟨N, hn⟩ := HX X hX
    refine ⟨N, fun r hr => ?_⟩
    obtain ⟨i, hl, hw, c, hi, hc, hm', hv, he, hg, ha, hb⟩ := hn r hr
    exact ⟨i, hl, hw, c, ⟨hi, hc, hm', hv, he, hg, ha, hb⟩⟩
  · intro H m K S hm ε hε
    obtain ⟨X₀, HX⟩ := H m K S hm ε hε
    refine ⟨X₀, fun X hX => ?_⟩
    obtain ⟨N, hn⟩ := HX X hX
    refine ⟨N, fun r hr => ?_⟩
    obtain ⟨i, hl, hw, c, g⟩ := hn r hr
    exact ⟨i, hl, hw, c, g.index, g.gap, g.multiple, g.divides,
      g.equal, g.large, g.left, g.right⟩

end CollisionNote
