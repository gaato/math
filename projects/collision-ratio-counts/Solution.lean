module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
import ArithmeticDerivative.Concentration.Phase.Derivative
import ArithmeticDerivative.Concentration.Windows.Spacing
import ArithmeticDerivative.Concentration.Inverse.Counting

/-!
# How many ratios approximate every collision rate?

An index n succeeds if the ratio (n+1)/n works at strict tolerance a/n.
We count these indices up to X and study consecutive differences between
successful indices in (X,2X]. The gaps between the original collision
inputs are separate quantities. Above the critical coefficient, the main
term oscillates and no rescaling gives a nondegenerate limiting gap law.
-/

@[expose] public section
noncomputable section
namespace CollisionCounts

open Real Filter Topology

/-- The ordinary arithmetic derivative, including D(0) = 0. -/
def D (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

def H : ℝ := 1 / (2 * log 2)

def R (n : ℕ) : ℝ := (D n : ℝ) / n / log n

/-- At ratio (n+1)/n, the multiplier c is also the gap between the inputs.
Require a multiple of m and a common output larger than K times the larger input. -/
def Hit (m K : ℕ) (r ε : ℝ) (n c : ℕ) : Prop :=
  K + 1 < n ∧ 0 < c ∧ m ∣ c ∧ c ∣ D (c*n) ∧ D (c*n) = D (c*(n+1)) ∧
  K * (c*(n+1)) < D (c*n) ∧ |R (c*n) - r| < ε ∧ |R (c*(n+1)) - r| < ε

/-- One ratio for all targets, with a possibly different gap for each. -/
def Covers (m K : ℕ) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ r ∈ Set.Icc 0 H, ∃ c : ℕ, Hit m K r ε n c

open ArithmeticDerivative.Collision
open ArithmeticDerivative.Collision.Ordinary

private theorem hit_iff (m K : ℕ) (r ε : ℝ) (n c : ℕ) :
    Hit m K r ε n c ↔ RateHit rule m K r ε n c := by
  have hr : rate rule = R := by
    funext x
    simp only [rate, R, rule, Int.cast_natCast]
    rfl
  constructor
  · rintro ⟨hi, hg, hm, hd, he, hk, hl, hu⟩
    refine ⟨hi, hg, hm, ?_, ?_, ?_, by rwa [hr], by rwa [hr]⟩
    · exact Int.natCast_dvd_natCast.mpr hd
    · exact congrArg Nat.cast he
    · rw [rule, abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast hk
  · intro h
    refine ⟨h.index, h.gap, h.multiple, Int.natCast_dvd_natCast.mp h.divides,
      Int.natCast_inj.mp h.equal, ?_, by rw [← hr]; exact h.left, by rw [← hr]; exact h.right⟩
    have hk := h.large
    rw [rule, abs_of_nonneg (Int.natCast_nonneg _)] at hk
    exact_mod_cast hk

private theorem covers_eq : Covers = Ordinary.Covers := by
  funext m K ε n
  simp only [Covers, Ordinary.Covers, hit_iff, H, topRate]

open Classical

/-- The number of successful indices from 1 to X, viewed as a real number. -/
def count (m K : ℕ) (a : ℝ) (X : ℕ) : ℝ :=
  ((Finset.Ioc 0 X).filter fun n : ℕ => Covers m K (a/n) n).card

/-- Round up each prime exponent of m to a multiple of its prime. -/
def rounded (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p^(m.factorization p + (p - m.factorization p % p) % p)

/-- The change of scale forced by the divisor m. -/
def ρ (m : ℕ) : ℝ :=
  exp (-(log (rounded m) - ((D (rounded m) / rounded m : ℕ) : ℝ) * log 4))

def normalized (m K : ℕ) (a : ℝ) (X : ℕ) : ℝ :=
  count m K a X / (X : ℝ)^(1 - H/a)

open ArithmeticDerivative.Collision.Ordinary.Phase

private theorem count_eq : count = inverseCount := by
  funext m K a X
  rw [count, covers_eq, inverseCount_card]

private theorem normalized_eq : normalized = Phase.ratio := by
  unfold normalized
  rw [count_eq]
  rfl

/-- The exact threshold for arbitrarily large successful indices and
the eventual count below it. At equality the modulus must be a power of two. -/
theorem threshold (m K : ℕ) (hm : 0 < m) (a : ℝ) :
    ((∃ᶠ n : ℕ in atTop, Covers m K (a/n) n) ↔
      H < a ∨ (a = H ∧ ∃ j : ℕ, m = 2^j)) ∧
    (a < H → ∃ d : ℝ, ∀ᶠ X in atTop, count m K a X = d) := by
  rw [covers_eq, count_eq]
  exact ⟨inverse_frequently_iff hm K a, subcritical_count hm K⟩

/-- At the boundary the two excluded exponents in the unrestricted
case are 1 and 3. A fixed power of two divisor changes only the offset. -/
theorem boundary (j K : ℕ) :
    (∀ X : ℕ, 8 ≤ X → count 1 0 H X = (Nat.log 2 X : ℝ) - 2) ∧
    (∃ d : ℝ, ∀ᶠ X : ℕ in atTop, count (2^j) K H X = (Nat.log 2 X : ℝ) + d) := by
  rw [count_eq]
  exact ⟨fun _ hx => critical_count hx, critical_count_offset j K⟩

/-- A single positive C¹ profile governs all m and K. It varies in
every neighbourhood of 1 and has multiplicative period 2^(a/H). -/
theorem periodicCount (a : ℝ) (ha : H < a) :
    ∃ W : ℝ → ℝ, ContDiffOn ℝ 1 W (Set.Ioi 0) ∧
      (∀ t : ℝ, 0 < t → 0 < W t ∧ W ((2 : ℝ)^(a/H) * t) = W t) ∧
      (∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < t ∧ |t-1| < δ ∧ W t ≠ W 1) ∧
      ∀ m : ℕ, 0 < m → ∀ K : ℕ, Tendsto
        (fun X : ℕ => normalized m K a X - ρ m ^ (H/a) * W (X / ρ m)) atTop (𝓝 0) := by
  have hb : (2 : ℝ)^(a/H) = Phase.base a := by
    rw [Phase.base, step, gamma, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    conv_rhs => lhs; rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [← exp_add, H, topRate]
    congr 1
    ring
  rw [normalized_eq, hb]
  exact ⟨wave a, wave_contDiff ha, fun _ ht => ⟨wave_pos ha ht, wave_period ha ht⟩,
    fun _ hδ => wave_varies ha hδ, fun _ hm K => inverse_asymptotic hm K ha⟩

/-- All subsequential limits form a nondegenerate compact interval. -/
theorem clusterInterval (a : ℝ) (ha : H < a) :
    ∃ l u : ℝ, 0 < l ∧ l < u ∧ ∀ m : ℕ, 0 < m → ∀ (K : ℕ) (c : ℝ),
      MapClusterPt c atTop (normalized m K a) ↔
        c ∈ Set.Icc (ρ m ^ (H/a) * l) (ρ m ^ (H/a) * u) := by
  rw [normalized_eq]
  exact cluster_interval ha

/-- Successful reduced indices in (X,2X]. -/
def block (m K : ℕ) (a : ℝ) (X : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2*X)).filter fun n => Covers m K (a/n) n

def near (s : Finset ℕ) (h : ℕ) : Finset ℕ :=
  s.filter fun i => ∃ j ∈ s, i ≠ j ∧ i ≤ j+h ∧ j ≤ i+h

private theorem block_eq : block = Windows.block := by
  unfold block
  rw [covers_eq]
  rfl

/-- At a smaller radius almost no point has a neighbour. At a larger
radius almost no point is isolated. -/
theorem spacing (m K : ℕ) (hm : 0 < m) (a : ℝ) (ha : H < a) (h : ℕ → ℕ) :
    (Tendsto (fun X => (h X : ℝ)/(X : ℝ)^(H/a)) atTop (𝓝 0) →
      Tendsto (fun X => ((near (block m K a X) (h X)).card : ℝ) /
        (block m K a X).card) atTop (𝓝 0)) ∧
    (Tendsto (fun X => (h X : ℝ)/(X : ℝ)^(H/a)) atTop atTop →
      Tendsto (fun X => ((block m K a X \ near (block m K a X) (h X)).card : ℝ) /
        (block m K a X).card) atTop (𝓝 0)) := by
  rw [block_eq]
  exact ⟨Windows.below_spacing hm K ha, Windows.above_spacing hm K ha⟩

def starts (s : Finset ℕ) : Finset ℕ :=
  s.filter fun i => (s.filter (i < ·)).Nonempty

/-- Only evaluated at indices with a successor. -/
def following (s : Finset ℕ) (i : ℕ) : ℕ :=
  if h : (s.filter (i < ·)).Nonempty then (s.filter (i < ·)).min' h else i

/-- Average f over consecutive index gaps divided by w. -/
def average (s : Finset ℕ) (w : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ i ∈ starts s, f ((following s i - i : ℕ) / w)) / (starts s).card

def Converges (s : ℕ → Finset ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
    ∃ c : ℝ, Tendsto (fun X : ℕ => average (s X) (w X) f) atTop (𝓝 c)

/-- Convergence occurs exactly when the normalization collapses the gaps to zero. -/
theorem gapLimit (m K : ℕ) (hm : 0 < m) (a : ℝ) (ha : H < a)
    (w : ℕ → ℝ) (hw : ∀ᶠ X in atTop, 0 < w X) :
    (Converges (block m K a) w ↔ Tendsto (fun X : ℕ => (X : ℝ)^(H/a) / w X) atTop (𝓝 0)) ∧
    (Converges (block m K a) w →
      ∀ f : ℝ → ℝ, Continuous f → (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
        Tendsto (fun X => average (block m K a X) (w X) f) atTop (𝓝 (f 0))) := by
  rw [block_eq]
  exact ⟨Windows.gap_converges_iff hm K ha hw, Windows.gap_limit_zero hm K ha hw⟩

/-- Even division by the sample mean leaves an oscillating statistic. -/
theorem meanGaps (m K : ℕ) (hm : 0 < m) (a : ℝ) (ha : H < a) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ c : ℝ, ¬ Tendsto (fun X => average (block m K a X)
        (average (block m K a X) 1 id) f) atTop (𝓝 c) := by
  rw [block_eq]
  exact Windows.no_mean_gap_limit hm K ha

end CollisionCounts
