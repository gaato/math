module

public import NumberTheory.Distribution.PrimeArcs.JointMoment
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds on a sum of capped valuations

The two-point bound allows the offsets to share powers of three.
All primes at least five together contribute a bounded factor.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs

open Finset Real

def cappedSum (s : Finset ℕ) (E : ℕ → ℕ) (n : ℕ) :=
  ∑ p ∈ s, (cap (E p) p n : ℝ) / p

variable {N d : ℕ} {E : ℕ → ℕ} {s : Finset ℕ}

theorem cappedSum_mod (he : ∀ p ∈ s, E p ≤ N) {i j : ℕ}
    (h : i ≡ j [MOD period N s]) : cappedSum s E i = cappedSum s E j := by
  refine sum_congr rfl fun p hp => ?_
  have hd := dvd_prod_of_mem (fun p => p^N) hp
  rw [cap_mod (h.of_dvd ((Nat.pow_dvd_pow p (he p hp)).trans hd))]

private theorem factorization (hs : ∀ p ∈ s, Nat.Prime p) (he : ∀ p ∈ s, E p ≤ N)
    (b c : ℕ) :
    avg (period N s) (fun n =>
      exp (log 16 * (cappedSum s E (d*n+b) + cappedSum s E (d*n+c)))) =
      ∏ p ∈ s, avg (p^N) (jointFactor (E p) p d b c) := by
  let f := fun p => jointFactor (E p) p d b c
  have hw : Periodic N f s := by
    intro p hp i j h
    have h' := (h.of_dvd (Nat.pow_dvd_pow p (he p hp))).mul_left d
    simp only [f,jointFactor,cap_mod (h'.add_right b),cap_mod (h'.add_right c)]
  rw [← avg_product hs hw]
  apply congrArg (avg _)
  funext n
  rw [cappedSum,cappedSum,← sum_add_distrib,mul_sum,exp_sum]
  rfl

private theorem nonneg (p d b c e N : ℕ) :
    0 ≤ avg (p^N) (jointFactor e p d b c) :=
  div_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) (by positivity)

/-- A uniform two-point estimate for primes at least five. -/
theorem large_primes_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : Finset ℕ} {E : ℕ → ℕ} {N d : ℕ},
      (∀ p ∈ s, Nat.Prime p ∧ 5 ≤ p) → (∀ p ∈ s, p.Coprime d) →
      (∀ p ∈ s, E p ≤ N) → ∀ b c : ℕ,
      avg (period N s) (fun n =>
        exp (log 16 * (cappedSum s E (d*n+b) + cappedSum s E (d*n+c)))) ≤ C := by
  let f (p : ℕ) := 1275 / (p:ℝ)^2
  have hsum : Summable f := by
    simpa only [f,mul_one_div] using
      ((summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 1275)
  refine ⟨exp (∑' i, f i),exp_pos _,?_⟩
  intro s E N d hs hd he b c
  rw [factorization (fun p hp => (hs p hp).1) he]
  refine le_trans ?_ (exp_le_exp.mpr (hsum.sum_le_tsum s (fun i _ => by unfold f; positivity)))
  rw [exp_sum]
  apply prod_le_prod₀ (fun _ _ => nonneg ..)
  intro p hp
  exact (joint_large (hs p hp).2 (hd p hp) (he p hp) b c).trans
    ((add_comm 1 (f p)).le.trans (add_one_le_exp _))

/-- Retain the dependence on the difference only at three. -/
theorem odd_primes_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : Finset ℕ} {E : ℕ → ℕ} {N d : ℕ},
      (∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) → (∀ p ∈ s, p.Coprime d) →
      (∀ p ∈ s, E p ≤ N) → ∀ b c l : ℕ, (∀ i, b ≡ c [MOD 3^i] → i ≤ l) →
      avg (period N s) (fun n =>
        exp (log 16 * (cappedSum s E (d*n+b) + cappedSum s E (d*n+c)))) ≤
      C * exp (log 16 * (l/3:ℝ)) := by
  obtain ⟨C,hC,h⟩ := large_primes_moment
  refine ⟨12*C,by positivity,?_⟩
  intro s E N d hs hd he b c l hl
  have hu (p) (hp : p ∈ s.erase 3) : Nat.Prime p ∧ 5 ≤ p := by
    obtain ⟨hn,hp⟩ := mem_erase.mp hp
    obtain ⟨h₁,h₂⟩ := hs p hp
    have h₃ : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ h₁)
    exact ⟨h₁,by omega⟩
  have hrest := h hu (fun p hp => hd p (mem_of_mem_erase hp))
    (fun p hp => he p (mem_of_mem_erase hp)) b c
  by_cases h₃ : 3 ∈ s
  · rw [factorization (fun p hp => (hs p hp).1) he,← mul_prod_erase _ _ h₃,
      mul_right_comm]
    rw [factorization (fun p hp => (hu p hp).1)
      (fun p hp => he p (mem_of_mem_erase hp))] at hrest
    exact mul_le_mul (joint_three (hd 3 h₃) (he 3 h₃) b c l hl) hrest
      (prod_nonneg fun _ _ => nonneg ..) (by positivity)
  · rw [erase_eq_of_notMem h₃] at hrest
    apply hrest.trans
    have he' : 1 ≤ exp (log 16 * (l/3:ℝ)) :=
      one_le_exp (mul_nonneg (log_nonneg (by norm_num)) (by positivity))
    exact le_trans (by linarith : C ≤ 12*C) (le_mul_of_one_le_right (by positivity) he')

end NumberTheory.Distribution.PrimeArcs
