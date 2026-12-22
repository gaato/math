module

public import NumberTheory.Computability.Integers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Primitive recursive evaluation with unreduced fractions

The denominator is always positive. Equality to zero is tested on the
numerator. For a nonzero fraction the valuation is the difference of the
two exponents, even when numerator and denominator share a factor.
-/

@[expose] public section
namespace NumberTheory

theorem primrec_factorization {p : ℕ} (hp : p.Prime) :
    Primrec fun n : ℕ => n.factorization p := by
  have hpw : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have h : PrimrecRel (fun n k : ℕ => n % p ^ k = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp .fst (hpw.comp (.const p) .snd)) (.const 0)
  refine (Primrec.nat_findGreatest Primrec.id h).of_eq fun n => ?_
  change Nat.findGreatest _ n = _
  by_cases hn : n = 0
  · subst n
    simp
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨le_trans (Nat.le_mul_of_pos_left _ hp.pos) Nat.mul_factorization_le,?_,?_⟩
  · exact fun _ => Nat.mod_eq_zero_of_dvd ((hp.pow_dvd_iff_le_factorization hn).mpr le_rfl)
  · exact fun k hk _ hd => hk.not_ge ((hp.pow_dvd_iff_le_factorization hn).mp
      (Nat.dvd_of_mod_eq_zero hd))

variable {α : Type} [Primcodable α] {f g : α → ℚ}

/-- A primitive recursive integer numerator and a positive natural denominator. -/
def Fraction (f : α → ℚ) : Prop :=
  ∃ (u : α → ℤ) (v : α → ℕ), Primrec u ∧ Primrec v ∧ ∀ a, 0 < v a ∧ f a = u a / (v a : ℚ)

namespace Fraction

theorem of_eq (hf : Fraction f) (h : ∀ a, f a = g a) : Fraction g := funext h ▸ hf

theorem integer {u : α → ℤ} (hu : Primrec u) : Fraction fun a => (u a : ℚ) :=
  ⟨u, fun _ => 1, hu, .const 1, fun _ => by simp⟩

theorem const (q : ℚ) : Fraction fun _ : α => q :=
  ⟨_,_, .const q.num, .const q.den, fun _ => ⟨q.den_pos,q.num_div_den.symm⟩⟩

theorem add (hf : Fraction f) (hg : Fraction g) : Fraction fun a => f a + g a := by
  obtain ⟨u,v,hu,hv,h⟩ := hf
  obtain ⟨r,s,hr,hs,k⟩ := hg
  refine ⟨_,_,IntegerComputation.add (IntegerComputation.mul hu (IntegerComputation.integer hs))
    (IntegerComputation.mul hr (IntegerComputation.integer hv)), Primrec.nat_mul.comp hv hs,
    fun a => ⟨Nat.mul_pos (h a).1 (k a).1,?_⟩⟩
  have hv' := (h a).1
  have hs' := (k a).1
  dsimp only
  rw [(h a).2,(k a).2]
  push_cast
  field_simp

theorem mul (hf : Fraction f) (hg : Fraction g) : Fraction fun a => f a * g a := by
  obtain ⟨u,v,hu,hv,h⟩ := hf
  obtain ⟨r,s,hr,hs,k⟩ := hg
  refine ⟨_,_,IntegerComputation.mul hu hr, Primrec.nat_mul.comp hv hs,
    fun a => ⟨Nat.mul_pos (h a).1 (k a).1,?_⟩⟩
  dsimp only
  rw [(h a).2,(k a).2,div_mul_div_comm,Int.cast_mul,Nat.cast_mul]

theorem zero (hf : Fraction f) : PrimrecPred fun a => f a = 0 := by
  obtain ⟨u,v,hu,hv,h⟩ := hf
  refine (Primrec.eq.comp hu (.const 0)).of_eq fun a => ?_
  simp [(h a).2, (h a).1.ne']

end Fraction

end NumberTheory
