module

public import ArithmeticDerivative.Conjectures.CollisionEdge.Definitions
public import ArithmeticDerivative.Questions.Addition.PairBudget
public import NumberTheory.FixedPrimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two slopes and their small prime factors

The same estimate turns the classical subspace input into a bound on two
slopes and gives an elementary count of pairs with prescribed large slopes.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real Filter NumberTheory.FixedPrimes NumberTheory.ConsecutivePowers

variable {x y k : ℕ} {η : ℝ}

private theorem one_cost (hη : 0 < η) (hk : 1 < k)
    (he : log 27 ≤ η * (k * log k)) (hx : 0 < x) :
    ∃ u, u ∣ x ∧ Below k u ∧ log 4 * slope rule x ≤ log u + η * log x ∧
      (¬2 ∣ x → log 27 * slope rule x ≤ log u + η * log x) := by
  obtain ⟨u,v,hu,hv,rfl,hs,hr⟩ := decompose k hx
  have hlarge := slope_bound ordinary_rule (fun p hp => by rw [D_prime hp]; rfl) hk v hr
  have ht : log 27 * slope rule v ≤ η * log ↑(u*v : ℕ) := by
    refine (mul_le_mul_of_nonneg_right he (slope_nonneg v)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlarge.trans (log_le_log (Nat.cast_pos.mpr hv)
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left v hu)))) hη.le
  have hc : log 4 * slope rule u ≤ log u := by
    have h := slope_bound ordinary_rule (fun p hp => by rw [D_prime hp]; rfl)
      (by decide : 1 < 2) u (fun _ hp _ => hp.two_le)
    simpa only [Height.log_four,Nat.cast_ofNat] using h
  refine ⟨u,dvd_mul_right ..,hs,?_,?_⟩
  · rw [ordinary_rule.slope_mul hu hv,mul_add]
    exact add_le_add hc ((mul_le_mul_of_nonneg_right Edge.lt27.le (slope_nonneg v)).trans ht)
  intro h
  have ho := odd_slope ordinary_rule (fun p hp => by rw [D_prime hp]; rfl) u
    (fun hd => h (dvd_mul_of_dvd_left hd v))
  rw [ordinary_rule.slope_mul hu hv,mul_add]
  exact add_le_add (by rwa [Height.log_twenty_seven]) ht

/-- The cutoff depends on the error alone. The cheaper coefficient log 4
is assigned to the larger slope even when that input is odd. -/
theorem small_prime_cost (hη : 0 < η) :
    ∃ k : ℕ, ∀ x y : ℕ, 0 < x → x < y → x.Coprime y →
      slope rule y ≤ slope rule x →
      ∃ u v, u ∣ x ∧ v ∣ y ∧ Below k u ∧ Below k v ∧
        log 4 * slope rule x + log 27 * slope rule y ≤ log u + log v + η * log y := by
  have he : 0 < η/2 := by positivity
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨k,hk,hle⟩ := ((eventually_gt_atTop (1:ℕ)).and
    (((ht.atTop_mul_atTop₀ (tendsto_log_atTop.comp ht)).const_mul_atTop he).eventually
      (eventually_ge_atTop (log 27)))).exists
  refine ⟨k,?_⟩
  intro x y hx hy hc hd
  obtain ⟨u,hu,hu',h₁,h₂⟩ := one_cost he hk hle hx
  obtain ⟨v,hv,hv',h₃,h₄⟩ := one_cost he hk hle (hx.trans hy)
  have hl := mul_le_mul_of_nonneg_left
    (log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hy.le)) he.le
  refine ⟨u,v,hu,hv,hu',hv',?_⟩
  by_cases ho : 2 ∣ y
  · have hn : ¬2 ∣ x := fun h =>
      Nat.prime_two.not_dvd_one ((Nat.dvd_gcd h ho).trans hc.gcd_eq_one.dvd)
    have hc' := mul_nonneg (sub_nonneg.mpr Edge.lt27.le) (sub_nonneg.mpr hd)
    linarith only [h₂ hn,h₃,hl,hc']
  linarith only [h₁,h₄ ho,hl]

/-- An alternative to the radical input. Only fixed sets of primes occur. -/
theorem budget_of_fixed_primes (h : Bound) : Height.PairBudget := by
  intro ε he
  have he' : 0 < ε/2 := by positivity
  obtain ⟨k,hk⟩ := small_prime_cost he'
  filter_upwards [h k (ε/2) he'] with y hy
  intro x hx hxy hc hd
  have hp : slope rule y ≤ slope rule x := by simpa [slope,rule] using hd
  obtain ⟨u,v,hu,hv,hu',hv',ht⟩ := hk x y hx hxy hc hp
  simp only [slope,rule,Int.cast_natCast] at ht
  linarith only [ht,hy x hx hxy hc u v hu hv hu' hv']

theorem budget_of_lines (h : FiniteLines) : Height.PairBudget :=
  budget_of_fixed_primes (bound_of_lines h)

end ArithmeticDerivative.Collision.Ordinary
