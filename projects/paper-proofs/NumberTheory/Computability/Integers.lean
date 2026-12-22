module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Primitive recursive integer arithmetic and polynomial specialization -/

@[expose] public section
namespace NumberTheory.IntegerComputation

open Polynomial Encodable

variable {α : Type} [Primcodable α] {u v : α → ℕ} {f g : α → ℤ}

private theorem encode_sub (m n : ℕ) :
    encode ((m : ℤ) - n) = 2 * (m - n) + (2 * (n - m) - 1) := by
  cases h : (m : ℤ) - n with
  | ofNat k => change (m : ℤ) - n = ↑k at h; change 2 * k = _; omega
  | negSucc k => change 2 * k + 1 = _; omega

theorem difference (hu : Primrec u) (hv : Primrec v) :
    Primrec fun x => (u x : ℤ) - v x := by
  apply Primrec.encode_iff.mp
  simp only [encode_sub]
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp hu hv))
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp hv hu)) (.const 1))

theorem integer (hu : Primrec u) : Primrec fun x => (u x : ℤ) :=
  (difference hu (.const 0)).of_eq fun x => by simp

theorem positivePart : Primrec Int.toNat := by
  have h : Primrec (@encode ℤ _) := Primrec.encode
  refine (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp h (.const 2)) (.const 0))
    (Primrec.nat_div.comp h (.const 2)) (.const 0)).of_eq ?_
  rintro (m | m)
  · change (if 2*m % 2 = 0 then 2*m / 2 else 0) = m
    split <;> omega
  · change (if (2*m+1) % 2 = 0 then (2*m+1) / 2 else 0) = 0
    split <;> omega

theorem negativePart : Primrec fun z : ℤ => (-z).toNat := by
  have h : Primrec (@encode ℤ _) := Primrec.encode
  refine (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp h (.const 2)) (.const 0))
    (.const 0) (Primrec.succ.comp (Primrec.nat_div.comp h (.const 2)))).of_eq ?_
  rintro (m | m)
  · change (if 2*m % 2 = 0 then 0 else (2*m / 2).succ) = (-(m : ℤ)).toNat
    split <;> omega
  · change (if (2*m+1) % 2 = 0 then 0 else ((2*m+1) / 2).succ) = (-Int.negSucc m).toNat
    split <;> omega

theorem absolute : Primrec Int.natAbs :=
  (Primrec.nat_add.comp positivePart negativePart).of_eq fun _ => by omega

theorem add (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x + g x :=
  (difference (Primrec.nat_add.comp (positivePart.comp hf) (positivePart.comp hg))
    (Primrec.nat_add.comp (negativePart.comp hf) (negativePart.comp hg))).of_eq fun _ => by omega

theorem mul (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x * g x := by
  refine (difference (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (positivePart.comp hf) (positivePart.comp hg))
    (Primrec.nat_mul.comp (negativePart.comp hf) (negativePart.comp hg)))
    (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (positivePart.comp hf) (negativePart.comp hg))
    (Primrec.nat_mul.comp (negativePart.comp hf) (positivePart.comp hg)))).of_eq fun x => ?_
  push_cast
  have e (z : ℤ) : (z.toNat : ℤ) - (-z).toNat = z := by omega
  linear_combination g x * e (f x) + (↑(f x).toNat - ↑(-f x).toNat) * e (g x)

theorem eval (P : ℤ[X]) : Primrec fun a : ℕ => P.eval (a : ℤ) := by
  induction P using Polynomial.induction_on with
  | C z => simpa using (Primrec.const (α := ℕ) z)
  | add _ _ hf hg => simpa using add hf hg
  | monomial n z ih =>
    simpa only [pow_succ, ← mul_assoc, eval_mul, eval_X, id_eq] using mul ih (integer Primrec.id)

theorem vector {n : ℕ} (P : Fin n → ℤ[X]) :
    Primrec fun a : ℕ => fun k => (P k).eval (a : ℤ) :=
  Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr fun k => eval (P k)).swap

end NumberTheory.IntegerComputation
