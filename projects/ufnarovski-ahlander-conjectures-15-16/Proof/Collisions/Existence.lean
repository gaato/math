module

public import Proof.Collisions.Steps
public import Proof.Collisions.Statements

/-!
# Elementary proofs of Conjectures 16 and 15

If d(2) vanishes, then 1 and 2 collide. Otherwise we can change sign
to make d(2) positive. Only one drop in one residue class is needed.
-/

@[expose] public section
namespace ArithmeticDerivative.Collision

/-- With positive d(2), use the fixed seed at 2. We need no prescribed
divisor of the gap, so m = 1 and only the seed slope must be exceeded. -/
private theorem pair {d : ℕ → ℤ} (h : LeibnizZ d) (ha : 0 < d 2) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ d a = d b := by
  obtain ⟨w, z, hw, dw, H⟩ := h.fixed_seed (by decide : 0 < 2) ha
  obtain ⟨t, n, ht, g, hn⟩ := H z.toNat
  have hd := g.large
  obtain ⟨j, _, hc, _, he, _⟩ := h.integral_gap (by decide : 0 < 2) ha hw dw
    Nat.one_pos 0 hn (by simp [h.one]; omega)
  exact ⟨_, _, Nat.mul_pos hc ((Nat.zero_le t).trans_lt g.index),
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) hc, (h.gap_iff n _).mpr he⟩

/-- Ufnarovski and Åhlander, Conjecture 16. -/
theorem positiveCollision : PositiveCollision := by
  intro f hf
  let d : ℕ → ℤ := fun n => f n
  have h : LeibnizZ d := fun m n => by simpa [d] using hf (m : ℤ) (n : ℤ)
  have hit : ∃ a b : ℕ, 0 < a ∧ a < b ∧ d a = d b := by
    rcases lt_trichotomy 0 (d 2) with hp | hz | hn
    · exact pair h hp
    · exact ⟨1, 2, Nat.one_pos, by decide, h.one.trans hz⟩
    · obtain ⟨a, b, ha, hab, he⟩ := pair h.negate (Int.neg_pos_of_neg hn)
      exact ⟨a, b, ha, hab, Int.neg_inj.mp he⟩
  obtain ⟨a, b, ha, hab, he⟩ := hit
  exact ⟨a, b, Int.ofNat_lt.mpr ha, Int.ofNat_lt.mpr (ha.trans hab),
    (Int.ofNat_lt.mpr hab).ne, he⟩

/-- Ufnarovski and Åhlander, Conjecture 15. -/
theorem noBijectiveDerivative : NoBijectiveDerivative :=
  positiveCollision.noBijectiveDerivative

end ArithmeticDerivative.Collision
