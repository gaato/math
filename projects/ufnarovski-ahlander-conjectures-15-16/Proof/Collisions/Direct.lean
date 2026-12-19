module

public import Proof.Collisions.Slopes
public import Proof.Collisions.Statements
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conjecture 15 from three outputs

An input p with f(p) = 1 realizes each positive integer k as the slope
of p^(p*k). A drop by k would then force a collision. Monotonicity
leaves only two possible inputs for the first three positive outputs.
-/

@[expose] public section
namespace ArithmeticDerivative.Collision

/-- An injective restriction to positive inputs would have to miss one
of 1, 2 and 3. No condition on the sign of the other outputs is required. -/
theorem misses_initial_three (f : ℤ → ℤ)
    (hf : ∀ x y : ℤ, f (x * y) = f x * y + x * f y)
    (hinj : Set.InjOn f (Set.Ioi 0)) : ¬ Set.SurjOn f (Set.Ioi 0) (Set.Icc 1 3) := by
  intro hsur
  let d (n : ℕ) := f n
  have h : LeibnizZ d := by
    intro x y
    simpa [d] using hf x y
  have hit (y : ℤ) (hy : 1 ≤ y ∧ y ≤ 3) : ∃ n : ℕ, 0 < n ∧ d n = y := by
    obtain ⟨x, hx, hxy⟩ := hsur (show y ∈ Set.Icc 1 3 from hy)
    change 0 < x at hx
    exact ⟨x.toNat, by omega, by simpa [d, Int.toNat_of_nonneg hx.le] using hxy⟩
  obtain ⟨p, hp, hdp⟩ := hit 1 (by decide)
  have hmono : Monotone d := by
    apply monotone_nat_of_le_succ
    intro n
    by_cases hn : n = 0
    · simp [hn, h.zero, h.one]
    by_contra! hlt
    let k := (d n - d (n + 1)).toNat
    let c := (p ^ p) ^ k
    have hc : 0 < c := by unfold c; positivity
    have hk : (k : ℤ) = d n - d (n + 1) := Int.toNat_of_nonneg (by omega)
    have hdc : d c = c * (d n - d (n + 1)) := by
      simpa [c, hk, hdp] using h.pow (h.self_pow p) k
    have he : d (c * n) = d (c * (n + 1)) := by
      rw [h, h c (n + 1), hdc, Nat.cast_succ]
      ring
    have hs : (↑(c * n) : ℤ) < ↑(c * (n + 1)) := by
      exact_mod_cast Nat.mul_lt_mul_of_pos_left (by omega : n < n + 1) hc
    exact hs.ne (hinj (show (0 : ℤ) < ↑(c * n) by positivity) (by
      change (0 : ℤ) < ↑(c * (n + 1))
      positivity) he)
  have h₁ := h.one
  have h₂ : d 2 ≠ d 1 := fun he =>
    (show (↑(2 : ℕ) : ℤ) ≠ ↑(1 : ℕ) by decide)
      (hinj (show (0 : ℤ) < ↑(2 : ℕ) by decide)
        (show (0 : ℤ) < ↑(1 : ℕ) by decide) he)
  have h₄ : 4 ≤ d 4 := by
    have hle := hmono (show 1 ≤ (2 : ℕ) by decide)
    have hm := h 2 2
    change d 4 = d 2 * (↑(2 : ℕ) : ℤ) + (↑(2 : ℕ) : ℤ) * d 2 at hm
    simp only [Nat.cast_ofNat] at hm
    omega
  have small (n : ℕ) (hn : 0 < n) (lo : 0 < d n) (hi : d n < 4) : n = 2 ∨ n = 3 := by
    have hlt : n < 4 := lt_of_not_ge fun he => hi.not_ge (h₄.trans (hmono he))
    by_cases he : n = 1
    · subst n
      omega
    omega
  obtain ⟨q, hq, hdq⟩ := hit 2 (by decide)
  obtain ⟨r, hr, hdr⟩ := hit 3 (by decide)
  have ep := small p hp (by omega) (by omega)
  have eq := small q hq (by omega) (by omega)
  have er := small r hr (by omega) (by omega)
  have hpq : p ≠ q := fun he => by rw [he] at hdp; omega
  have hpr : p ≠ r := fun he => by rw [he] at hdp; omega
  have hqr : q ≠ r := fun he => by rw [he] at hdq; omega
  omega

/-- Direct proof of Conjecture 15 using only the first three positive outputs. -/
theorem noBijectiveDerivativeDirect : NoBijectiveDerivative := by
  intro f hf hb
  apply misses_initial_three f hf hb.injOn
  intro y hy
  exact hb.surjOn (show 0 ≤ y from le_trans (by decide : (0 : ℤ) ≤ 1) hy.1)

end ArithmeticDerivative.Collision
