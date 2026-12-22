module

public import ArithmeticDerivative.Conjectures.Collisions.Slopes
public import ArithmeticDerivative.Conjectures.Collisions.Statements
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conjecture 15 from one or three outputs

An input p with f(p) = 1 realizes each positive integer k as the slope
of p^(p*k). A drop by k would then force a collision. Monotonicity
leaves only two possible inputs for the first three positive outputs.
Alternatively, comparing powers of 2 and 3 rules out even the output 1.
-/

@[expose] public section
namespace ArithmeticDerivative.Collision

private theorem restrict_nat {f : ℤ → ℤ} (hf : IntegerLeibniz f) :
    LeibnizZ (fun n : ℕ => f n) := by
  intro x y
  simpa using hf x y

private theorem strict_of_one {f : ℤ → ℤ} (hf : IntegerLeibniz f)
    (hinj : Set.InjOn f (Set.Ioi 0)) {p : ℕ} (hp : 0 < p) (hdp : f p = 1) :
    StrictMonoOn (fun n : ℕ => f n) (Set.Ioi 0) := by
  let d (n : ℕ) := f n
  have h : LeibnizZ d := restrict_nat hf
  change d p = 1 at hdp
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
  intro a ha b hb hab
  exact lt_of_le_of_ne (hmono hab.le) fun he =>
    hab.ne (Int.ofNat_injective (hinj (Int.natCast_pos.mpr ha) (Int.natCast_pos.mpr hb) he))

/-- An integer derivative injective on positive inputs must miss 1.
The comparison of powers only uses the product rule and strict increase. -/
theorem misses_one {f : ℤ → ℤ} (hf : IntegerLeibniz f)
    (hinj : Set.InjOn f (Set.Ioi 0)) : 1 ∉ f '' Set.Ioi 0 := by
  rintro ⟨x, hx, hx1⟩
  change 0 < x at hx
  let d (n : ℕ) := f n
  have h : LeibnizZ d := restrict_nat hf
  have hp : 0 < x.toNat := by omega
  have hdp : d x.toNat = 1 := by simpa [d, Int.toNat_of_nonneg hx.le] using hx1
  have inc : StrictMonoOn d (Set.Ioi 0) := strict_of_one hf hinj hp hdp
  have h₁ := h.one
  have h₂ : d 2 = 1 := by
    have lo : d 1 < d 2 := inc (by decide) (by decide) (by decide)
    have hne : x.toNat ≠ 1 := by intro he; rw [he] at hdp; omega
    have hi : d 2 ≤ d x.toNat := inc.monotoneOn (by decide) hp (by omega)
    omega
  have h89 : d 8 < d 9 := inc (by decide) (by decide) (by decide)
  have h27 : d 27 < d 32 := inc (by decide) (by decide) (by decide)
  have h4 := h 2 2
  have h8 := h 4 2
  have h9 := h 3 3
  have h27' := h 9 3
  have h32 := h 4 8
  norm_num at h4 h8 h9 h27' h32
  omega

/-- Direct proof of Conjecture 15 requiring only a preimage of 1. -/
theorem noBijectiveDerivativeOfOne : NoBijectiveDerivative := by
  intro f hf hb
  exact misses_one hf hb.injOn (hb.surjOn (show (1 : ℤ) ∈ Set.Ici 0 by decide))

/-- An injective restriction to positive inputs would have to miss one
of 1, 2 and 3. No condition on the sign of the other outputs is required. -/
theorem misses_initial_three (f : ℤ → ℤ)
    (hf : ∀ x y : ℤ, f (x * y) = f x * y + x * f y)
    (hinj : Set.InjOn f (Set.Ioi 0)) : ¬ Set.SurjOn f (Set.Ioi 0) (Set.Icc 1 3) := by
  intro hsur
  let d (n : ℕ) := f n
  have h : LeibnizZ d := restrict_nat hf
  have hit (y : ℤ) (hy : 1 ≤ y ∧ y ≤ 3) : ∃ n : ℕ, 0 < n ∧ d n = y := by
    obtain ⟨x, hx, hxy⟩ := hsur (show y ∈ Set.Icc 1 3 from hy)
    change 0 < x at hx
    exact ⟨x.toNat, by omega, by simpa [d, Int.toNat_of_nonneg hx.le] using hxy⟩
  obtain ⟨p, hp, hdp⟩ := hit 1 (by decide)
  have inc : StrictMonoOn d (Set.Ioi 0) := strict_of_one hf hinj hp hdp
  have h₁ := h.one
  have h₄ : 4 ≤ d 4 := by
    have hle : d 1 < d 2 := inc (by decide) (by decide) (by decide)
    have hm := h 2 2
    change d 4 = d 2 * (↑(2 : ℕ) : ℤ) + (↑(2 : ℕ) : ℤ) * d 2 at hm
    simp only [Nat.cast_ofNat] at hm
    omega
  have small (n : ℕ) (hn : 0 < n) (lo : 0 < d n) (hi : d n < 4) : n = 2 ∨ n = 3 := by
    have hlt : n < 4 := lt_of_not_ge fun he => hi.not_ge (h₄.trans (inc.monotoneOn (by decide) hn he))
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
