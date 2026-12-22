module

public import ArithmeticDerivative.Partial.Rational.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Sixteen independent readings at derivative depth four

A branch takes the step y ↦ y + 2p Dₚ(y) for p = 3 or 5. A fourth
letter reads the change in valuation across the third step. We prescribe
the sixteen changes simultaneously by constructing the tree backwards.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.HigherOperators.Branching

open ArithmeticDerivative.PartialQ

def prime (p : Bool) : ℕ := if p then 5 else 3

theorem hp (p : Bool) : (prime p).Prime := by cases p <;> decide

def step (p : Bool) (x : ℚ) := x + (2 * (prime p : ℚ)) * partialD (prime p) x

def v (p : Bool) (x : ℚ) := padicValRat (prime p) x
private def t (p : Bool) (x : ℚ) := ((2 * v p x + 1 : ℤ) : ℚ)

private theorem tn (p : Bool) (x : ℚ) : t p x ≠ 0 :=
  Int.cast_ne_zero.mpr (by omega)

private theorem factor (p : Bool) (x : ℚ) : step p x = x * t p x := by
  change x + (2 * (prime p : ℚ)) * dp (prime p) x = _
  rw [dp_eq (hp p)]
  unfold t v
  push_cast
  have hn : (prime p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp p).ne_zero
  field_simp
  ring

theorem sn (p : Bool) {x : ℚ} (hx : x ≠ 0) : step p x ≠ 0 := by
  rw [factor]
  exact mul_ne_zero hx (tn _ _)

def inc (x : ℚ) (p q : Bool) := v q (step p x) - v q x

private theorem readInc {x : ℚ} (hx : x ≠ 0) (p q : Bool) :
    inc x p q = v q (t p x) := by
  have : Fact (prime q).Prime := ⟨hp q⟩
  rw [inc, factor, v, padicValRat.mul hx (tn _ _)]
  simp [v]

def seed (f : Bool → ℕ) := 3 ^ f false * 5 ^ f true

private theorem seed_pos (f : Bool → ℕ) : 0 < seed f := by unfold seed; positivity

private theorem small (p : Bool) (n : ℕ) (hn : n.Prime) (hne : prime p ≠ n) :
    v p n = 0 := by
  rw [v, padicValRat.of_nat, ← Nat.factorization_def _ (hp p), hn.factorization,
    Finsupp.single_eq_of_ne hne, Nat.cast_zero]

private theorem seed_val (f : Bool → ℕ) (p : Bool) : v p (seed f) = f p := by
  have : Fact (prime p).Prime := ⟨hp p⟩
  unfold v seed
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, padicValRat.mul (by positivity) (by positivity),
    padicValRat.pow, padicValRat.pow]
  cases p
  · rw [show padicValRat (prime false) (↑(3:ℕ)) = 1 from padicValRat.self (hp false).one_lt,
      show padicValRat (prime false) (↑(5:ℕ)) = 0 from
      small false 5 (by decide) (by decide)]
    simp
  · rw [show padicValRat (prime true) (↑(5:ℕ)) = 1 from padicValRat.self (hp true).one_lt,
      show padicValRat (prime true) (↑(3:ℕ)) = 0 from
      small true 3 (by decide) (by decide)]
    simp

def pack (B : ℕ) (f : Bool → ℕ) := 2^B * seed f

theorem big (B : ℕ) (f : Bool → ℕ) : B < pack B f :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ (seed_pos f))

private theorem packed (B : ℕ) (f : Bool → ℕ) (r : Bool) :
    v r (2 * (pack B f : ℚ)) = f r := by
  have : Fact (prime r).Prime := ⟨hp r⟩
  have h2 : padicValRat (prime r) 2 = 0 := by
    simpa [v] using small r 2 (by decide) (by cases r <;> decide)
  have h := seed_pos f
  unfold pack v
  push_cast
  rw [padicValRat.mul (by norm_num) (by positivity), padicValRat.mul (by positivity)
    (by positivity), padicValRat.pow, h2, mul_zero, zero_add, zero_add]
  exact seed_val f r

theorem inc_nonneg {x : ℚ} (hx : x ≠ 0) (p q : Bool) : 0 ≤ inc x p q := by
  rw [readInc hx, v, t, padicValRat.of_int]
  exact Int.natCast_nonneg _

theorem root (a : Bool → Bool → ℕ) :
    ∃ x : ℕ, 0 < x ∧ ∀ p q, inc x p q = a p q := by
  let u (p : Bool) := seed (a p) / 2
  refine ⟨seed u, seed_pos _, fun p q => ?_⟩
  have ho : Odd (seed (a p)) :=
    (Odd.pow (by decide : Odd (3:ℕ))).mul (Odd.pow (by decide : Odd (5:ℕ)))
  have he : t p (seed u) = (seed (a p) : ℚ) := by
    rw [t, seed_val, ← Int.cast_natCast (R := ℚ) (seed (a p))]
    congr 1
    rw [Nat.odd_iff] at ho
    unfold u
    omega
  rw [readInc (Nat.cast_ne_zero.mpr (seed_pos _).ne'), he, seed_val]

/-- The old multiplier has strictly higher valuation than the added term. -/
theorem advance {x : ℚ} (hx : x ≠ 0) (p q r : Bool) (B : ℕ) (f : Bool → ℕ)
    (he : inc x p q = pack B f) (hlt : (f r : ℤ) < inc x q r) :
    inc (step p x) q r = f r := by
  have : Fact (prime r).Prime := ⟨hp r⟩
  have eq : t q (step p x) = 2 * (pack B f : ℚ) + t q x := by
    rw [← Int.cast_natCast (R := ℚ) (pack B f), ← he]
    unfold inc t
    push_cast
    ring
  have hn := tn q (step p x)
  have hb := big B f
  have hpos : 0 < pack B f := by omega
  rw [eq] at hn
  rw [readInc hx] at hlt
  rw [readInc (sn p hx), eq, v, padicValRat.add_eq_of_lt hn (by positivity) (tn q x)
    (by change v r _ < v r _; rw [packed]; exact hlt)]
  exact packed B f r

abbrev Leaf := Bool × Bool × Bool × Bool

def reading (x : ℚ) (w : Leaf) : ℤ :=
  inc (step w.2.1 (step w.1 x)) w.2.2.1 w.2.2.2

def bound (f : Bool → ℕ) := max (f false) (f true)

theorem below (f : Bool → ℕ) (p : Bool) : f p ≤ bound f := by
  cases p
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- All sixteen increments can be specified independently, including zeros. -/
theorem prescribe (a : Leaf → ℕ) :
    ∃ x : ℚ, x ≠ 0 ∧ ∀ w, reading x w = a w := by
  let b p r s := pack (bound fun q => a (p,q,r,s)) (fun i => a (p,r,s,i))
  let c r s := pack (bound fun p => b p r s) (b r s)
  obtain ⟨x,hpos,hc⟩ := root c
  have hx : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hb (p q r : Bool) : inc (step p x) q r = b p q r := by
    apply advance hx p q r _ (b p q) (hc p q)
    rw [hc, Int.ofNat_lt]
    exact lt_of_le_of_lt (below (fun i => b i q r) p) (big _ _)
  refine ⟨x,hx,?_⟩
  rintro ⟨p,q,r,s⟩
  apply advance (sn p hx) q r s _ (fun i => a (p,q,r,i)) (hb p q r)
  rw [hb, Int.ofNat_lt]
  exact lt_of_le_of_lt (below (fun i => a (p,i,r,s)) q) (big _ _)

/-- Four binary digits, with the low bit first. -/
def address (i : Fin 16) : Leaf :=
  (i.val.testBit 0, i.val.testBit 1, i.val.testBit 2, i.val.testBit 3)

private theorem distinct : ∀ i j, address i = address j → i = j := by decide

variable {k : ℕ}

def slot (hk : k ≤ 15) (i : Fin (k+1)) := address ⟨i.val, by omega⟩

def data (hk : k ≤ 15) (x : ℚ) (i : Fin k) :=
  reading x (slot hk i.succ) - reading x (slot hk 0)

theorem allData (hk : k ≤ 15) (z : Fin k → ℤ) :
    ∃ x : ℚ, x ≠ 0 ∧ ∀ i, data hk x i = z i := by
  have hi : Function.Injective (slot hk) := by
    intro i j h
    exact Fin.ext (congrArg (@Fin.val 16) (distinct _ _ h))
  let B := Finset.univ.sup (fun i => (z i).natAbs)
  let f : Fin (k+1) → ℕ := Fin.cases B (fun i => (z i + B).toNat)
  obtain ⟨x,hx,h⟩ := prescribe (Function.extend (slot hk) f (fun _ => 0))
  refine ⟨x,hx,fun i => ?_⟩
  have hl : (z i).natAbs ≤ B := Finset.le_sup (f := fun j => (z j).natAbs) (Finset.mem_univ i)
  rw [data,h,h,hi.extend_apply,hi.extend_apply]
  simp only [f, Fin.cases_succ, Fin.cases_zero]
  omega

/-- Linear combinations cost no derivative depth. Each axis costs one. -/
inductive Op : ℕ → (ℚ → ℚ) → Prop where
  | ident {d} : Op d (fun x => x)
  | scale {d f} (c : ℚ) : Op d f → Op d (fun x => c * f x)
  | add {d f g} : Op d f → Op d g → Op d (fun x => f x + g x)
  | diff {d f} (p : Bool) : Op d f → Op (d+1) (fun x => partialD (prime p) (f x))

theorem Op.built {d f} (h : Op d f) : BuiltOn {3,5} f := by
  induction h with
  | ident => simpa only [one_mul] using BuiltOn.scalar (S := ({3,5} : Set ℕ)) 1
  | scale c _ ih => exact (BuiltOn.scalar c).comp ih
  | add _ _ a b => exact a.add b
  | diff p _ ih => exact (BuiltOn.axis _ (hp p) (by cases p <;> simp [prime])).comp ih

theorem Op.weaken {d f} (h : Op d f) : Op (d+1) f := by
  induction h with
  | ident => exact .ident
  | scale c _ ih => exact .scale c ih
  | add _ _ a b => exact a.add b
  | diff p _ ih => exact .diff p ih

theorem Op.branch {d f} (h : Op d f) (p : Bool) :
    Op (d+1) (fun x => step p (f x)) :=
  h.weaken.add (.scale _ (.diff p h))

/-- Homogeneous forms of degree j in outputs of depth at most four. -/
inductive Form : ℕ → (ℚ → ℚ) → Prop where
  | const (a : ℚ) : Form 0 (fun _ => a)
  | op {f} : Op 4 f → Form 1 f
  | add {j f g} : Form j f → Form j g → Form j (fun x => f x + g x)
  | mul {i j f g} : Form i f → Form j g → Form (i+j) (fun x => f x * g x)

theorem Form.hom {j f} (h : Form j f) : HomOn {3,5} j f := by
  induction h with
  | const a => exact .const a
  | op a => exact .op a.built
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

def ratio (p : Bool) (f : ℚ → ℚ) : Pair :=
  ⟨fun x => (prime p : ℚ) * partialD (prime p) (f x), f⟩

def minus (a b : Pair) := a.add ((Pair.lit (-1)).mul b)

def leaf (w : Leaf) : Pair :=
  let y := fun x => step w.2.1 (step w.1 x)
  minus (ratio w.2.2.2 (fun x => step w.2.2.1 (y x))) (ratio w.2.2.2 y)

def encode (hk : k ≤ 15) : Expr k → Pair
  | .lit a => Pair.lit a
  | .var i => minus (leaf (slot hk i.succ)) (leaf (slot hk 0))
  | .add f g => (encode hk f).add (encode hk g)
  | .mul f g => (encode hk f).mul (encode hk g)

def degree : Expr k → ℕ
  | .lit _ => 0
  | .var _ => 4
  | .add f g | .mul f g => degree f + degree g

def equation (hk : k ≤ 15) (f : Expr k) (x : ℚ) := (encode hk f).num x * x

private def grading : Pair.Grading :=
  ⟨Form, Form.const, Form.add, Form.mul⟩

private abbrev Correct := Pair.Correct grading

private theorem correctMinus {i j : ℕ} {a b : Pair} {u w : ℚ → ℤ}
    (ha : Correct i a u) (hb : Correct j b w) :
    Correct (i+j) (minus a b) (fun x => u x - w x) := by
  simpa only [Branching.minus, zero_add, neg_one_mul, sub_eq_add_neg] using
    ha.plus ((Pair.correctLit grading (-1)).times hb)

private theorem correctRatio (p : Bool) {f : ℚ → ℚ} (h : Op 3 f)
    (hn : ∀ x, x ≠ 0 → f x ≠ 0) :
    Correct 1 (ratio p f) (fun x => v p (f x)) := by
  refine ⟨.op (.scale _ (.diff p h)), .op h.weaken, fun x hx => ⟨hn x hx,?_⟩⟩
  change (prime p : ℚ) * dp (prime p) (f x) = _
  rw [dp_eq (hp p)]
  unfold v
  have hp' : (prime p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp p).ne_zero
  field_simp
  exact mul_comm _ _

private theorem correctLeaf (w : Leaf) : Correct 2 (leaf w) (fun x => reading x w) := by
  obtain ⟨p,q,r,s⟩ := w
  have hy : Op 2 (fun x => step q (step p x)) := (Op.ident.branch p).branch q
  exact correctMinus (correctRatio s (hy.branch r) (fun _ hx => sn r (sn q (sn p hx))))
    (correctRatio s hy.weaken (fun _ hx => sn q (sn p hx)))

private theorem correctExpr (hk : k ≤ 15) (f : Expr k) :
    Correct (degree f) (encode hk f) (fun x => f.value (data hk x)) := by
  induction f with
  | lit a => exact Pair.correctLit grading a
  | var i => exact correctMinus (correctLeaf (slot hk i.succ)) (correctLeaf (slot hk 0))
  | add _ _ a b => exact a.plus b
  | mul _ _ a b => exact a.times b

/-- Up to fifteen integer variables, two fixed primes and at most four
nested derivatives. The final factor x ensures that zero is always a root. -/
theorem depthFourTest (hk : k ≤ 15) (f : Expr k) :
    Form (degree f + 1) (equation hk f) ∧
    (Dense {x : ℚ | equation hk f x = 0} ↔ ∃ z : Fin k → ℤ, f.value z = 0) ∧
    ({x : ℚ | equation hk f x = 0} = {0} ↔ ¬∃ z : Fin k → ℤ, f.value z = 0) := by
  obtain ⟨hj,_,h⟩ := correctExpr hk f
  have hh : Form (degree f + 1) (equation hk f) := hj.mul (.op .ident)
  refine ⟨hh,?_⟩
  apply homogeneousTest f hh.hom (by simp [equation]) (data hk) (allData hk)
  intro x hx
  obtain ⟨hd,he⟩ := h x hx
  rw [equation,he]
  simp [mul_eq_zero,hx,hd]

end ArithmeticDerivative.HigherOperators.Branching
