module

public import ArithmeticDerivative.Conjectures.Collisions.Direct
public import ArithmeticDerivative.Conjectures.Collisions.Relative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive inputs and the unique odd extension

The values at positive inputs determine the entire integer derivative.
The auxiliary value assigned at the natural number zero is irrelevant.
-/

@[expose] public section
namespace ArithmeticDerivative

namespace IntegerLeibniz

variable {f g : ℤ → ℤ}

theorem at_zero (h : IntegerLeibniz f) : f 0 = 0 := by simpa using h 0 0

theorem odd (h : IntegerLeibniz f) (x : ℤ) : f (-x) = -f x := by
  have h₁ : f 1 = 0 := by simpa using h 1 1
  have h₂ := h (-1) (-1)
  rw [show (-1:ℤ) * (-1) = 1 by decide,h₁] at h₂
  simp only [one_mul,mul_one,mul_neg,neg_mul] at h₂
  have he : f (-1) = 0 := by omega
  simpa [he] using h (-1) x

theorem ext_positive (hf : IntegerLeibniz f) (hg : IntegerLeibniz g)
    (he : ∀ n : ℕ, 0 < n → f n = g n) : f = g := by
  have h (n : ℕ) : f n = g n := by
    rcases n.eq_zero_or_pos with rfl|hn
    · exact hf.at_zero.trans hg.at_zero.symm
    exact he n hn
  funext x
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg x
  · exact h n
  rw [hf.odd,hg.odd,h]

end IntegerLeibniz

namespace Collision

/-- The product rule restricted to strictly positive inputs. -/
def PositiveRule (d : ℕ → ℤ) : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → d (x*y) = d x * y + x * d y

def oddExtension (d : ℕ → ℤ) (x : ℤ) := x.sign * d x.natAbs

variable {d : ℕ → ℤ}

theorem oddExtension_positive {n : ℕ} (hn : 0 < n) : oddExtension d n = d n := by
  rw [oddExtension,Int.natAbs_natCast,Int.sign_eq_one_of_pos (Int.natCast_pos.mpr hn),one_mul]

theorem PositiveRule.extend (h : PositiveRule d) : IntegerLeibniz (oddExtension d) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx,oddExtension]
  by_cases hy : y = 0
  · simp [hy,oddExtension]
  simp only [oddExtension,Int.natAbs_mul,Int.sign_mul,h _ _ (Int.natAbs_pos.mpr hx)
    (Int.natAbs_pos.mpr hy)]
  calc
    _ = x.sign * d x.natAbs * (y.sign * y.natAbs)
        + (x.sign * x.natAbs) * (y.sign * d y.natAbs) := by ring
    _ = _ := by rw [Int.sign_mul_natAbs,Int.sign_mul_natAbs]

theorem extension_iff : PositiveRule d ↔
    ∃! f : ℤ → ℤ, IntegerLeibniz f ∧ ∀ n : ℕ, 0 < n → f n = d n := by
  constructor
  · intro h
    refine ⟨oddExtension d,⟨h.extend,fun _ hn => oddExtension_positive hn⟩,?_⟩
    rintro f ⟨hf,he⟩
    exact hf.ext_positive h.extend fun n hn => (he n hn).trans (oddExtension_positive hn).symm
  rintro ⟨f,⟨hf,he⟩,_⟩ x y hx hy
  rw [← he (x*y) (Nat.mul_pos hx hy),← he x hx,← he y hy,Nat.cast_mul,hf]

theorem PositiveRule.close (h : PositiveRule d) : CloseCollisions d := by
  intro m N hm
  obtain ⟨n,c,hn,hc,hd,he⟩ := close_collisions h.extend m N hm
  have hp : 0 < n := (Nat.zero_le _).trans_lt hn
  dsimp only at he
  rw [oddExtension_positive (Nat.mul_pos hc hp),
    oddExtension_positive (Nat.mul_pos hc (Nat.succ_pos n))] at he
  exact ⟨n,c,hn,hc,hd,he⟩

/-- The adjacent multiples statement with hypotheses only on positive inputs. -/
theorem PositiveRule.collision (h : PositiveRule d) :
    ∃ c n : ℕ, 0 < c ∧ 0 < n ∧ d (c*n) = d (c*(n+1)) := by
  obtain ⟨n,c,hn,hc,_,he⟩ := h.close 1 0 Nat.one_pos
  exact ⟨c,n,hc,hn,he⟩

/-- The short direct proof also needs no assumption at zero or negative inputs. -/
theorem PositiveRule.misses_one (h : PositiveRule d) (hi : Set.InjOn d (Set.Ioi 0)) :
    1 ∉ d '' Set.Ioi 0 := by
  have he (x : ℤ) (hx : 0 < x) : oddExtension d x = d x.toNat := by
    simpa only [Int.toNat_of_nonneg hx.le] using
      (oddExtension_positive (d := d) (show 0 < x.toNat by omega))
  have inj : Set.InjOn (oddExtension d) (Set.Ioi 0) := by
    intro x hx y hy heq
    change 0 < x at hx
    change 0 < y at hy
    rw [he x hx,he y hy] at heq
    have := hi (show 0 < x.toNat by omega) (show 0 < y.toNat by omega) heq
    omega
  rintro ⟨n,hn,hn'⟩
  exact Collision.misses_one h.extend inj ⟨n,Int.natCast_pos.mpr hn,
    (oddExtension_positive hn).trans hn'⟩

end Collision
end ArithmeticDerivative
