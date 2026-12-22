module

public import ArithmeticDerivative.Partial.Rational.Branching
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-! # Independent readings at arbitrary depth -/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.HigherOperators.Branching.Level

variable {n k : ℕ}

/-- Store the prefix in reverse order so that the last step is at index zero. -/
abbrev Word (n : ℕ) := (Fin n → Bool) × Bool × Bool

def walk : (n : ℕ) → (Fin n → Bool) → ℚ → ℚ
  | 0, _, x => x
  | n+1, w, x => step (w 0) (walk n (fun i => w i.succ) x)

theorem walk_ne (w : Fin n → Bool) {x : ℚ} (hx : x ≠ 0) : walk n w x ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih => exact sn _ (ih _)

theorem walk_op (w : Fin n → Bool) : Op n (walk n w) := by
  induction n with
  | zero => exact .ident
  | succ n ih => exact (ih (fun i => w i.succ)).branch (w 0)

def read (x : ℚ) (w : Word n) := inc (walk n w.1 x) w.2.1 w.2.2

private def push (p : Bool) (w : Fin n → Bool) : Fin (n+1) → Bool := Fin.cases p w

/-- At depth n + 2 all the readings can be prescribed at one positive integer. -/
theorem prescribe (a : Word n → ℕ) :
    ∃ x : ℕ, 0 < x ∧ ∀ w, read x w = a w := by
  induction n with
  | zero =>
    obtain ⟨x,hx,h⟩ := root (fun p q => a (Fin.elim0,p,q))
    refine ⟨x,hx,?_⟩
    rintro ⟨w,p,q⟩
    rw [Subsingleton.elim w (Fin.elim0 : Fin 0 → Bool)]
    exact h p q
  | succ n ih =>
    let b (w : Word n) := pack (bound fun p => a (push p w.1,w.2))
      (fun r => a (push w.2.1 w.1,w.2.2,r))
    obtain ⟨x,hx,h⟩ := ih b
    refine ⟨x,hx,?_⟩
    rintro ⟨u,q,r⟩
    let w := fun i : Fin n => u i.succ
    have hu : push (u 0) w = u := by
      funext i
      cases i using Fin.cases <;> simp [push,w]
    have h₁ := h (w,u 0,q)
    have h₂ := h (w,q,r)
    change inc (walk n w x) q r = _ at h₂
    have ha := advance (walk_ne w (Nat.cast_ne_zero.mpr hx.ne')) (u 0) q r
      (bound fun p => a (push p w,u 0,q)) (fun s => a (push (u 0) w,q,s)) h₁
      (by
        rw [h₂, Int.ofNat_lt]
        exact lt_of_le_of_lt (below (fun p => a (push p w,q,r)) (u 0)) (big _ _))
    rw [hu] at ha
    exact ha

theorem card (n : ℕ) : Fintype.card (Word n) = 2^(n+2) := by
  simp [Word, Fintype.card_prod, pow_add]

def slots (hk : k ≤ 2^(n+2)) : Fin k ↪ Word n :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by rw [card,Fintype.card_fin]; exact hk))

/-- Reserve one slot as a common offset for signed integers. -/
def data (e : Fin (k+1) ↪ Word n) (x : ℚ) (i : Fin k) := read x (e i.succ) - read x (e 0)

theorem allData (e : Fin (k+1) ↪ Word n) (z : Fin k → ℤ) :
    ∃ x : ℚ, x ≠ 0 ∧ ∀ i, data e x i = z i := by
  let B := Finset.univ.sup (fun i => (z i).natAbs)
  let f : Fin (k+1) → ℕ := Fin.cases B (fun i => (z i + B).toNat)
  obtain ⟨x,hx,h⟩ := prescribe (Function.extend e f (fun _ => 0))
  refine ⟨x,Nat.cast_ne_zero.mpr hx.ne',fun i => ?_⟩
  have hl : (z i).natAbs ≤ B := Finset.le_sup (f := fun j => (z j).natAbs) (Finset.mem_univ i)
  rw [data,h,h,e.injective.extend_apply,e.injective.extend_apply]
  simp only [f, Fin.cases_succ, Fin.cases_zero]
  omega

end ArithmeticDerivative.HigherOperators.Branching.Level
