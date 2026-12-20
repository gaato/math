module

public import NumberTheory.Correlations.PowerSpacing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A composite prime power is separated at the cubic scale
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations
open Finset Real Filter Topology

variable {p q e f a b M : ℕ}

private theorem mixed_bound (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (he : 0 < e) (hf : 0 < f) (h₁ : p^e ≤ M) (h₂ : q^f ≤ M)
    (hc : 2 ≤ e ∨ 2 ≤ f) :
    1 / (8*(M:ℝ)^3) ≤ coefficient (p^e) - coefficient (q^f) := by
  have hqM : (q:ℝ) ≤ M := by exact_mod_cast (Nat.le_pow hf).trans h₂
  have hpq : (p:ℝ)+1 ≤ q := by exact_mod_cast (show p+1 ≤ q from hlt)
  have hn := hq.pos
  have hm : 0 < M := (pow_pos hn f).trans_le h₂
  have hp' := hp.pos
  have hs : (p:ℝ)^2 ≤ M := by
    rcases hc with hc|hc
    · exact_mod_cast (Nat.pow_le_pow_right hp' hc).trans h₁
    exact_mod_cast (Nat.pow_le_pow_left hlt.le 2).trans
      ((Nat.pow_le_pow_right hn hc).trans h₂)
  apply le_trans _ (bases_separated hp hq hlt he f)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rcases le_total (2*(p:ℝ)) q with h|h
  · rw [pow_succ' (q:ℝ) 3]
    have hl : (q:ℝ) ≤ 2*(q-p:ℝ) := by linarith
    exact mul_le_mul hl ((pow_le_pow_left₀ (by positivity) hqM 3).trans
      (by linarith [show (0:ℝ) ≤ (M:ℝ)^3 by positivity])) (by positivity) (by linarith)
  have hy : (q:ℝ)^2 ≤ 4*M :=
    (pow_le_pow_left₀ (by positivity) h 2).trans (by linarith)
  have hz : (q:ℝ)^4 ≤ 4*(M:ℝ)^3 := by
    rw [show (q:ℝ)^4 = (q:ℝ)^2*(q:ℝ)^2 by ring,
      show 4*(M:ℝ)^3 = 4*(M:ℝ)*(M:ℝ)^2 by ring]
    exact mul_le_mul hy (pow_le_pow_left₀ (by positivity) hqM 2) (by positivity) (by positivity)
  linarith only [hz,mul_le_mul_of_nonneg_right hpq (show (0:ℝ) ≤ (M:ℝ)^3 by positivity),
    show (0:ℝ) ≤ (M:ℝ)^3 by positivity]

/-- Any pair of prime powers containing a nonprime stays farther
apart than the closest pairs of primes for all sufficiently large M. -/
theorem composite_separation (ha : IsPrimePow a) (hb : IsPrimePow b)
    (haM : a ≤ M) (hbM : b ≤ M) (hne : a ≠ b) (hc : ¬(a.Prime ∧ b.Prime)) :
    1 / (8*(M:ℝ)^3) ≤ |coefficient a - coefficient b| := by
  obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff a).mp ha
  obtain ⟨q,f,hq,hf,rfl⟩ := (isPrimePow_nat_iff b).mp hb
  have hv : 2 ≤ e ∨ 2 ≤ f := by
    by_contra! h
    rw [show e = 1 by omega,show f = 1 by omega,pow_one,pow_one] at hc
    exact hc ⟨hp,hq⟩
  rcases lt_trichotomy p q with h|rfl|h
  · exact (mixed_bound hp hq h he hf haM hbM hv).trans (le_abs_self _)
  · have hu : 1/(8*(M:ℝ)^3) ≤ 1/(M:ℝ)^3 := by
      have hm : 0 < M := by omega
      apply one_div_le_one_div_of_le (by positivity)
      linarith [show (0:ℝ) ≤ (M:ℝ)^3 by positivity]
    rcases lt_or_gt_of_ne (show e ≠ f by rintro rfl; exact hne rfl) with hlt|hlt
    · rw [abs_sub_comm]
      exact hu.trans ((same_base hp hlt hbM).trans (le_abs_self _))
    exact hu.trans ((same_base hp hlt haM).trans (le_abs_self _))
  rw [abs_sub_comm]
  exact (mixed_bound hq hp h hf he hbM haM hv.symm).trans (le_abs_self _)

/-- Bounded fourth-power scaled gaps between prime powers must be
between primes once the search range is large. -/
theorem close_are_prime (ha : IsPrimePow a) (hb : IsPrimePow b)
    (haM : a ≤ M) (hbM : b ≤ M) (hne : a ≠ b)
    (h : (M:ℝ)^4 * |coefficient a - coefficient b| < (M:ℝ)/8) :
    a.Prime ∧ b.Prime := by
  by_contra hc
  have hm : 0 < M := by omega
  have hl := composite_separation ha hb haM hbM hne hc
  have ht := mul_le_mul_of_nonneg_left hl (show 0 ≤ (M:ℝ)^4 by positivity)
  rw [show (M:ℝ)^4 * (1/(8*(M:ℝ)^3)) = (M:ℝ)/8 by field_simp] at ht
  exact h.not_ge ht

end NumberTheory.Correlations
