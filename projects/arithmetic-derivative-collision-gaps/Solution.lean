module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ArithmeticDerivative.Conjectures.CollisionScales
import DerivativeATG.Edge

/-!
# Distances and second-order growth at collisions of the arithmetic derivative

Let D be the function on natural numbers that is one on primes and obeys the
product rule. A collision consists of a < b with D(a) = D(b).
Write H = 1 / log 4 and R(n) = D(n) / (n log n).
A collision can have b/a tending to one while both rates tend to H.
We ask how far apart the inputs can be and how fast the two rates approach H.
Only edgeBound, rightBound and nearest use the shared abc estimate.
-/

@[expose] public section
noncomputable section
namespace CollisionDistance

open Real Filter Topology

def H : ℝ := 1 / log 4

/-- Difference from the maximal slope, in units of log log n. -/
def Q (D : ℕ → ℕ) (n : ℕ) : ℝ := (H * log n - (D n : ℝ) / n) / log (log n)

/-- The relative gap, in units of log log b / log b. -/
def T (a b : ℕ) : ℝ := ((↑(b - a : ℕ) : ℝ) / a) * log b / log (log b)

/-- The divisibility, growth and limit requirements at the first order. -/
def sequence (D m : ℕ → ℕ) (r : ℝ) (a b : ℕ → ℕ) : Prop :=
  (∀ i, 1 < a i ∧ a i < b i ∧ m i ∣ b i - a i ∧
    Nat.gcd (a i) (b i) = b i - a i ∧ b i - a i ∣ D (a i) ∧ D (a i) = D (b i)) ∧
  Tendsto a atTop atTop ∧
  Tendsto (fun i => (b i : ℝ) / a i) atTop (𝓝 1) ∧
  Tendsto (fun i => (D (a i) : ℝ) / b i) atTop atTop ∧
  Tendsto (fun i => (D (a i) : ℝ) / a i / log (a i)) atTop (𝓝 r) ∧
  Tendsto (fun i => (D (b i) : ℝ) / b i / log (b i)) atTop (𝓝 r)

open ArithmeticDerivative Collision Collision.Ordinary

private theorem ceiling_eq : H = topRate :=
  (div_eq_iff Edge.pos4.ne').mpr topRate_log.symm

private theorem sequence_iff (m : ℕ → ℕ) (r : ℝ) (a b : ℕ → ℕ) :
    sequence D m r a b ↔ RateSequence rule m r a b := by
  simp only [sequence, RateSequence, rate, rule, Int.ofNat_inj, Int.cast_natCast,
    Int.natCast_dvd_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]

private theorem Q_eq : Q D = secondRate := by
  funext n
  simp only [Q, ceiling_eq, secondRate, deficit, slope, rule, Int.cast_natCast]

/-- A finite bound at every collision. Even the common power of two
is forced to be large, and it divides the gap. -/
theorem commonPower (D : ℕ → ℕ) (hp : ∀ p : ℕ, p.Prime → D p = 1)
    (hmul : ∀ a b, D (a*b) = D a*b + a*D b)
    (a b : ℕ) (ha : 0 < a) (hab : a < b) (he : D a = D b)
    (ε : ℝ) (hε : 0 ≤ ε) (hr : (1-ε)*H ≤ (D b : ℝ) / b / log b) :
    (b:ℝ)^(1-2*ε) ≤ ↑(ordProj[2] (a.gcd b) : ℕ) ∧
    ordProj[2] (a.gcd b) ∣ b-a ∧ (↑(b-a : ℕ):ℝ) ≤ ε*b := by
  rw [ArithmeticDerivative.unique D hp hmul] at he hr
  rw [ceiling_eq] at hr
  have hh : (1-ε)*topRate ≤ rate rule b := by
    simpa only [rate, rule, Int.cast_natCast] using hr
  obtain ⟨hl,_,_,hu⟩ := gap_near_max ha hab he hε hh
  exact ⟨hl,(Nat.ordProj_dvd _ 2).trans
    (Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)),hu⟩

/-- At every positive rate r the greatest limiting coefficient is H/r.
At zero every nonnegative finite coefficient is possible. -/
theorem relativeLimits (D : ℕ → ℕ) (hp : ∀ p : ℕ, p.Prime → D p = 1)
    (hmul : ∀ a b, D (a*b) = D a*b + a*D b)
    (m : ℕ → ℕ) (hm : ∀ i, 0 < m i) (r t : ℝ) :
    (∃ a b, sequence D m r a b ∧ Tendsto (fun i => T (a i) (b i)) atTop (𝓝 t)) ↔
      0 ≤ r ∧ r ≤ H ∧ 0 ≤ t ∧ r*t ≤ H := by
  rw [ArithmeticDerivative.unique D hp hmul]
  simp only [sequence_iff, ceiling_eq]
  exact relative_iff hm r t

/-- No limit of the gap exponent is assumed. At the top rate, even
the greatest common divisor must have logarithmic exponent one. -/
theorem largeGaps (D : ℕ → ℕ) (hp : ∀ p : ℕ, p.Prime → D p = 1)
    (hmul : ∀ a b, D (a*b) = D a*b + a*D b)
    (a b : ℕ → ℕ) (h : ∀ i, 1 < a i ∧ a i < b i ∧ D (a i) = D (b i))
    (hb : Tendsto b atTop atTop)
    (hr : Tendsto (fun i => (D (b i) : ℝ) / b i / log (b i)) atTop (𝓝 H)) :
    Tendsto (fun i => log (Nat.gcd (a i) (b i)) / log (b i)) atTop (𝓝 1) ∧
    Tendsto (fun i => log ↑(b i - a i : ℕ) / log (b i)) atTop (𝓝 1) := by
  rw [ArithmeticDerivative.unique D hp hmul] at h hr
  rw [ceiling_eq] at hr
  apply forced_at_top (Eventually.of_forall h) hb
  simpa only [rate, rule, Int.cast_natCast] using hr

/-- Construct every pair of limits in the region, with prescribed divisors.
This direction uses no abc estimate. -/
theorem edgeRealization (D : ℕ → ℕ) (hp : ∀ p : ℕ, p.Prime → D p = 1)
    (hmul : ∀ a b, D (a*b) = D a*b + a*D b)
    (m : ℕ → ℕ) (hm : ∀ i, 0 < m i) (x y : ℝ)
    (h : x ≤ y ∧ y - x ≤ H ∧ log 27 * H ≤ log 4 * x + log 27 * y) :
    ∃ a b, sequence D m H a b ∧
      Tendsto (fun i => Q D (a i)) atTop (𝓝 x) ∧
      Tendsto (fun i => Q D (b i)) atTop (𝓝 y) := by
  rw [ArithmeticDerivative.unique D hp hmul]
  rw [ceiling_eq] at h
  simp only [sequence_iff, ceiling_eq, Q_eq]
  exact EdgeRegion.realize h hm

/-- Every value on the ray is possible for the larger input.
The construction uses no abc estimate. -/
theorem rightRealization (D : ℕ → ℕ) (hp : ∀ p : ℕ, p.Prime → D p = 1)
    (hmul : ∀ a b, D (a*b) = D a*b + a*D b) (y : ℝ) (hy : H - 1 / log 108 ≤ y) :
    ∃ a b : ℕ → ℕ, (∀ i, 0 < a i ∧ a i < b i ∧ D (a i) = D (b i)) ∧
      Tendsto b atTop atTop ∧ Tendsto (fun i => Q D (b i)) atTop (𝓝 y) := by
  rw [ArithmeticDerivative.unique D hp hmul, Q_eq]
  rw [ceiling_eq] at hy
  exact right_edge_realize hy

/-- The shared abc estimate excludes every point outside the region. -/
theorem edgeBound (D : ℕ → ℕ) (hp : ∀ p : ℕ, p.Prime → D p = 1)
    (hmul : ∀ a b, D (a*b) = D a*b + a*D b)
    (m a b : ℕ → ℕ) (x y : ℝ) (h : sequence D m H a b)
    (hx : Tendsto (fun i => Q D (a i)) atTop (𝓝 x))
    (hy : Tendsto (fun i => Q D (b i)) atTop (𝓝 y)) :
    x ≤ y ∧ y - x ≤ H ∧ log 27 * H ≤ log 4 * x + log 27 * y := by
  rw [ArithmeticDerivative.unique D hp hmul] at h hx hy
  rw [sequence_iff, ceiling_eq] at h
  rw [Q_eq] at hx hy
  rw [ceiling_eq]
  exact EdgeLimit.mem (m := m) ⟨a,b,h,hx,hy⟩ ATG.pair_budget

/-- The lower bound uses the shared abc estimate. It applies to all
collisions without any restriction on the gap or first-order rates. -/
theorem rightBound (D : ℕ → ℕ) (hp : ∀ p : ℕ, p.Prime → D p = 1)
    (hmul : ∀ a b, D (a*b) = D a*b + a*D b)
    (a b : ℕ → ℕ) (h : ∀ i, 0 < a i ∧ a i < b i ∧ D (a i) = D (b i))
    (hb : Tendsto b atTop atTop)
    (y : ℝ) (hy : Tendsto (fun i => Q D (b i)) atTop (𝓝 y)) :
    H - 1 / log 108 ≤ y := by
  rw [ArithmeticDerivative.unique D hp hmul] at h hy
  rw [Q_eq] at hy
  rw [ceiling_eq]
  exact Edge.lower ATG.pair_budget h hb hy

/-- When Q(b) tends to its least finite limit, the scaled gap tends
to zero. The gap and the largest common power of two both have size
b / (log b)^(1+o(1)). No equality of the gap and the gcd is assumed. -/
theorem nearest (D : ℕ → ℕ) (hp : ∀ p : ℕ, p.Prime → D p = 1)
    (hmul : ∀ a b, D (a*b) = D a*b + a*D b)
    (a b : ℕ → ℕ) (h : ∀ i, 0 < a i ∧ a i < b i ∧ D (a i) = D (b i))
    (hb : Tendsto b atTop atTop)
    (hy : Tendsto (fun i => Q D (b i)) atTop (𝓝 (H - 1/log 108))) :
    Tendsto (fun i => T (a i) (b i)) atTop (𝓝 0) ∧
    Tendsto (fun i => (log (b i) - log ↑(b i-a i : ℕ)) / log (log (b i))) atTop (𝓝 1) ∧
    Tendsto (fun i => (log (b i) - log ↑(ordProj[2] ((a i).gcd (b i)) : ℕ)) /
      log (log (b i))) atTop (𝓝 1) := by
  rw [ArithmeticDerivative.unique D hp hmul] at h hy
  simp only [Q_eq, ceiling_eq] at hy
  exact ATG.corner_gaps h hb hy

end CollisionDistance
