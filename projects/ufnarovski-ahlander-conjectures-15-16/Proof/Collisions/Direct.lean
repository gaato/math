module

public import Proof.Collisions.Slopes
public import Proof.Collisions.Statements
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Conjecture 15 from one or three outputs

An input p with f(p) = 1 realizes each positive integer k as the slope
of p^(p*k). A drop by k would then force a collision. Monotonicity
leaves only two possible inputs for the first three positive outputs.
Comparing powers of 2 and 3 gives a second contradiction using 1 alone.
-/

@[expose] public section
namespace ArithmeticDerivative.Collision

private theorem strict_of_one {d : ℕ → ℤ} (h : LeibnizZ d)
    (hinj : Set.InjOn d (Set.Ioi 0)) {p : ℕ} (hp : 0 < p) (hdp : d p = 1) :
    StrictMonoOn d (Set.Ioi 0) := by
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
    have he := (h.gap_iff n c).mpr hdc
    exact (Nat.mul_lt_mul_of_pos_left n.lt_succ_self hc).ne
      (hinj (Nat.mul_pos hc (Nat.pos_of_ne_zero hn)) (Nat.mul_pos hc n.succ_pos) he)
  intro a ha b hb hab
  exact lt_of_le_of_ne (hmono hab.le) fun he => hab.ne (hinj ha hb he)

/-- Directly exclude a preimage of 1 by comparing 8 with 9 and 27 with 32. -/
theorem LeibnizZ.misses_one {d : ℕ → ℤ} (h : LeibnizZ d)
    (hinj : Set.InjOn d (Set.Ioi 0)) : 1 ∉ d '' Set.Ioi 0 := by
  rintro ⟨p, hp, hdp⟩
  change 0 < p at hp
  have inc := strict_of_one h hinj hp hdp
  have h₁ := h.one
  have h₂ : d 2 = 1 := by
    have lo : d 1 < d 2 := inc (by decide) (by decide) (by decide)
    have hne : p ≠ 1 := by rintro rfl; omega
    have hi : d 2 ≤ d p := inc.monotoneOn (by decide) hp (by omega)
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
  have inj : Set.InjOn d (Set.Ioi 0) := by
    intro a ha b hb he
    exact Int.ofNat_injective (hinj (Int.natCast_pos.mpr ha) (Int.natCast_pos.mpr hb) he)
  have inc := strict_of_one h inj hp hdp
  have h₁ := h.one
  have h₄ : 4 ≤ d 4 := by
    have hlt : d 1 < d 2 := inc (by decide) (by decide) (by decide)
    have hm := h 2 2
    norm_num at hm
    omega
  have small (n : ℕ) (hn : 0 < n) (lo : 0 < d n) (hi : d n < 4) : n = 2 ∨ n = 3 := by
    have hlt : n < 4 := lt_of_not_ge fun he =>
      hi.not_ge (h₄.trans (inc.monotoneOn (by decide) hn he))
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
