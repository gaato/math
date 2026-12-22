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
    ∃ c n : ℕ, 0 < c ∧ 0 < n ∧ d (c * n) = d (c * (n + 1)) := by
  obtain ⟨w, z, hw, dw, H⟩ := h.fixed_seed (by decide : 0 < 2) ha
  obtain ⟨t, n, ht, g, hn⟩ := H z.toNat
  have hd := g.large
  obtain ⟨j, _, hc, _, he, _⟩ := h.integral_gap (by decide : 0 < 2) ha hw dw
    Nat.one_pos 0 hn (by simp [h.one]; omega)
  exact ⟨_, n, hc, (Nat.zero_le t).trans_lt g.index, (h.gap_iff n _).mpr he⟩

/-- Keep the common factor and the two consecutive quotients as witnesses. -/
theorem LeibnizZ.adjacent {d : ℕ → ℤ} (h : LeibnizZ d) :
    ∃ c n : ℕ, 0 < c ∧ 0 < n ∧ d (c * n) = d (c * (n + 1)) := by
  rcases lt_trichotomy 0 (d 2) with hp | hz | hn
  · exact pair h hp
  · exact ⟨1, 1, Nat.one_pos, Nat.one_pos, h.one.trans hz⟩
  · obtain ⟨c, n, hc, hn, he⟩ := pair h.negate (Int.neg_pos_of_neg hn)
    exact ⟨c, n, hc, hn, Int.neg_inj.mp he⟩

/-- Ufnarovski and Åhlander, Conjecture 16. -/
theorem positiveCollision : PositiveCollision := by
  intro f hf
  let d : ℕ → ℤ := fun n => f n
  have h : LeibnizZ d := fun m n => by simpa [d] using hf (m : ℤ) (n : ℤ)
  obtain ⟨c, n, hc, hn, he⟩ := h.adjacent
  have ha := Nat.mul_pos hc hn
  have hab := Nat.mul_lt_mul_of_pos_left n.lt_succ_self hc
  exact ⟨↑(c * n), ↑(c * (n + 1)), Int.ofNat_lt.mpr ha, Int.ofNat_lt.mpr (ha.trans hab),
    (Int.ofNat_lt.mpr hab).ne, he⟩

/-- Ufnarovski and Åhlander, Conjecture 15. -/
theorem noBijectiveDerivative : NoBijectiveDerivative :=
  positiveCollision.noBijectiveDerivative

end ArithmeticDerivative.Collision
