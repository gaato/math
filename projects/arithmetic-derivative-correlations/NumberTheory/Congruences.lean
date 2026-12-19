module

public import Mathlib.Data.ZMod.Basic

/-!
# One free variable modulo a positive integer

In the primorial problem the variable is a digit, and in a progression
it is the index of a multiple of the modulus.
-/

public section
namespace NumberTheory

theorem linear_residue {m b : ℕ} (hm : 0 < m) (hb : m.Coprime b) (a : ℕ) :
    ∃ r < m, ∀ i : ℕ, m ∣ a + b*i ↔ i % m = r := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime b m).mpr hb.symm
  let z := -(↑u⁻¹ : ZMod m) * a
  refine ⟨z.val,z.val_lt,fun i => ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.val_natCast]
  push_cast
  rw [← hu]
  have hz : (u : ZMod m) * z = -(a:ZMod m) := by
    unfold z
    rw [← mul_assoc, mul_neg, Units.mul_inv, neg_mul, one_mul]
  rw [add_comm, add_eq_zero_iff_eq_neg, ← hz, u.isUnit.mul_right_inj]
  exact ⟨fun h => congrArg ZMod.val h, fun h => ZMod.val_injective m h⟩

end NumberTheory
