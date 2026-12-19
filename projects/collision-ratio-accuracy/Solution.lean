module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import ArithmeticDerivative.Conjectures.CollisionIndices.Powers
import ArithmeticDerivative.Concentration.Collisions

/-!
# The accuracy and cost of a single collision ratio

For the ordinary arithmetic derivative all rates lie in [0,H], with H = 1/log 4.
We ask when scaling n and n+1 gives collisions approximating every rate
in this interval. All errors are strict. The exact criterion has one
exceptional index. At logarithmic precision the budget for log c has
a sharp transition between zero and positive density.
-/

@[expose] public section
noncomputable section
namespace CollisionAccuracy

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

def drop (n : ℕ) : ℝ := (D n : ℝ) - D (n+1)

/-- A ratio supports some collision exactly at a weak decrease of D. -/
theorem minimumGap (n : ℕ) :
    ((∃ c : ℕ, 0 < c ∧ D (c*n) = D (c*(n+1))) ↔ D (n+1) ≤ D n) ∧
    (∀ d : ℕ, D n = D (n+1) + d →
      IsLeast {c : ℕ | 0 < c ∧ D (c*n) = D (c*(n+1))} (4^d)) := by
  exact ⟨scalable_iff n, fun _ h => minimum_gap (n := n) h⟩

/-- Testing the endpoints suffices except for one additional inequality at n = 8. -/
theorem endpoints (n K : ℕ) (ε : ℝ) :
    Covers 1 K ε n ↔ (∃ c, Hit 1 K 0 ε n c) ∧ (∃ c, Hit 1 K H ε n c) ∧
      (n = 8 → (H - 4 / (3 * log 12)) / 2 < ε) := by
  simp only [covers_eq, hit_iff]
  exact exact_endpoints n K ε

/-- At a strict drop the threshold is explicit. The first error term
is the shortfall at the larger input for the smallest possible gap. -/
theorem optimalError (n K : ℕ) (ε : ℝ) (hd : 0 < drop n) :
    Covers 1 K ε n ↔ K + 1 < n ∧ (K : ℝ) < drop n + (D (n+1) : ℝ) / ↑(n+1) ∧
      H - (drop n + (D (n+1) : ℝ) / ↑(n+1)) / (drop n * log 4 + log ↑(n+1)) < ε ∧
      (n = 8 → (H - 4 / (3 * log 12)) / 2 < ε) := by
  rw [covers_eq]
  simpa only [loss, ArithmeticDerivative.Collision.slope, rule, Int.cast_natCast, drop,
    decline, exception, H, topRate, show D = ArithmeticDerivative.D from rfl]
    using (optimal (n := n) (K := K) (ε := ε) hd)

/-- The missing power 8 is the sole interior obstruction at precision H/n. -/
theorem inverseThreshold (n K : ℕ) :
    Covers 1 K (H/n) n ↔ K+1 < n ∧ (n = 4 ∨ ∃ k : ℕ, 4 ≤ k ∧ n = 2^k) := by
  rw [covers_eq]
  exact inverse_iff n K

open Classical in
/-- Natural density, counting integers in [0,X). -/
def HasDensity (P : ℕ → Prop) (d : ℝ) : Prop :=
  Tendsto (fun X : ℕ => (∑ n ∈ Finset.range X, if P n then (1 : ℝ) else 0) / X)
    atTop (𝓝 d)

/-- At tolerance a log n / n we impose the same upper bound on every log c. -/
def Affordable (m K : ℕ) (a B : ℝ) (n : ℕ) : Prop :=
  ∀ r ∈ Set.Icc 0 H, ∃ c : ℕ, Hit m K r (a * log n / n) n c ∧
    log c ≤ B * (n : ℝ)^2 / log n

/-- The density equals that of an explicit band of normalized drops.
Equality at the budget threshold gives density zero. -/
theorem budget (m K : ℕ) (hm : 0 < m) (a B : ℝ) (ha : 0 < a) :
    ∃ d : ℝ, HasDensity (Affordable m K a B) d ∧
      HasDensity (fun n => H^2/a * n ≤ drop n ∧ drop n < a*B*n) d ∧
      (0 < d ↔ H^2 < a^2 * B) := by
  refine ⟨mass (topRate^2/a) (a*B), ?_, band_density _ _, critical_mass_pos ha⟩
  have he : Affordable m K a B =
      fun n : ℕ => CoversWithin m K (a * log n / n) (B * (n : ℝ)^2 / log n) n := by
    funext n
    simp only [Affordable, CoversWithin, hit_iff, H, topRate]
  rw [he]
  exact critical_budget hm K ha B

end CollisionAccuracy
