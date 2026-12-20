module

public import ArithmeticDerivative.Conjectures.CollisionGaps.Full
public import ArithmeticDerivative.Conjectures.CollisionGaps.Limits

/-!
# The two outer edges for the ordinary derivative
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

variable {m : ℕ → ℕ}

/-- Every ordinary rate can be retained while the gap has exponent one. -/
theorem full_iff (hm : ∀ i, 0 < m i) (r : ℝ) :
    JointLimit rule m r 1 ↔ r ∈ Set.Icc 0 topRate := by
  have hn : rule ≠ 0 := by
    intro he
    have h := congrFun he 2
    change (D 2 : ℤ) = 0 at h
    rw [D_prime Nat.prime_two] at h
    contradiction
  rw [ordinary_rule.full_gap_iff hn hm, spectrum_eq]

/-- Conversely the top rate forces exponent one. -/
theorem top_iff (hm : ∀ i, 0 < m i) (θ : ℝ) :
    JointLimit rule m topRate θ ↔ θ = 1 := by
  constructor
  · intro h
    exact le_antisymm h.exponent_mem.2 (rateBound_strictMono.le_iff_le.mp
      (rateBound_one.le.trans h.ordinary_bound))
  · rintro rfl
    exact (full_iff hm _).mpr ⟨topRate_pos.le, le_rfl⟩

/-- Subpower gaps force the same upper bound as coprime inputs. -/
theorem subpower_bound {r : ℝ} (h : JointLimit rule m r 0) :
    r ≤ coprimeBound := by
  simpa [rateBound] using h.ordinary_bound

end ArithmeticDerivative.Collision.Ordinary
