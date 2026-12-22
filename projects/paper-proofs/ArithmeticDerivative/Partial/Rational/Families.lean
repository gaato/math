module

public import ArithmeticDerivative.Partial.Rational.Levels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Homogeneous families with a fixed tree of operators and a scalar parameter -/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.HigherOperators.Branching.Level
open ArithmeticDerivative.PartialQ

variable {n k d i j : ℕ}

/-- One finite expression for all parameters. Its operator leaves are independent
of the parameter, which enters only as a degree-zero scalar. -/
inductive Family (d : ℕ) : ℕ → (ℕ → ℚ → ℚ) → Prop where
  | lit (z : ℤ) : Family d 0 (fun _ _ => z)
  | param : Family d 0 (fun a _ => a)
  | op {f} : Op d f → Family d 1 (fun _ => f)
  | add {j f g} : Family d j f → Family d j g → Family d j (fun a x => f a x + g a x)
  | mul {i j f g} : Family d i f → Family d j g → Family d (i+j) (fun a x => f a x * g a x)

private theorem built {f} (h : Op d f) : Built f := by
  induction h with
  | ident => simpa only [one_mul] using BuiltOn.scalar (S := Set.univ) 1
  | scale c _ ih => exact (BuiltOn.scalar c).comp ih
  | add _ _ a b => exact a.add b
  | diff p _ ih => exact (BuiltOn.axis _ (hp p) (Set.mem_univ _)).comp ih

theorem Family.hom {f} (h : Family d j f) (a : ℕ) : Hom j (f a) := by
  induction h with
  | lit z => exact .const z
  | param => exact .const a
  | op h => exact .op (built h)
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v

private structure Represents (d j : ℕ) (p : ℕ → Pair) (u : ℕ → ℚ → ℤ) : Prop where
  num : Family d j (fun a => (p a).num)
  den : Family d j (fun a => (p a).den)
  eval : ∀ a x, x ≠ 0 → (p a).den x ≠ 0 ∧ (p a).num x = (u a x : ℚ) * (p a).den x

variable {p q : ℕ → Pair} {u v' : ℕ → ℚ → ℤ}

private theorem lit (z : ℤ) : Represents d 0 (fun _ => Pair.lit z) (fun _ _ => z) :=
  ⟨.lit z, by simpa [Pair.lit] using Family.lit (d := d) 1,
    fun _ _ _ => ⟨one_ne_zero,(mul_one _).symm⟩⟩

private theorem Represents.add (h : Represents d i p u) (g : Represents d j q v') :
    Represents d (i+j) (fun a => (p a).add (q a)) (fun a x => u a x + v' a x) := by
  refine ⟨(h.num.mul g.den).add (by rw [Nat.add_comm]; exact g.num.mul h.den),
    h.den.mul g.den, fun a x hx => ?_⟩
  obtain ⟨hn,he⟩ := h.eval a x hx
  obtain ⟨gn,ge⟩ := g.eval a x hx
  exact ⟨mul_ne_zero hn gn, by simp only [Pair.add,he,ge,Int.cast_add]; ring⟩

private theorem Represents.mul (h : Represents d i p u) (g : Represents d j q v') :
    Represents d (i+j) (fun a => (p a).mul (q a)) (fun a x => u a x * v' a x) := by
  refine ⟨h.num.mul g.num,h.den.mul g.den, fun a x hx => ?_⟩
  obtain ⟨hn,he⟩ := h.eval a x hx
  obtain ⟨gn,ge⟩ := g.eval a x hx
  exact ⟨mul_ne_zero hn gn, by simp only [Pair.mul,he,ge,Int.cast_mul]; ring⟩

private theorem Represents.sub (h : Represents d i p u) (g : Represents d j q v') :
    Represents d (i+j) (fun a => minus (p a) (q a)) (fun a x => u a x - v' a x) := by
  simpa only [minus,zero_add,neg_one_mul,sub_eq_add_neg] using h.add ((lit (-1)).mul g)

private theorem val (r : Bool) {f : ℚ → ℚ} (h : Op d f) (hn : ∀ x, x ≠ 0 → f x ≠ 0) :
    Represents (d+1) 1 (fun _ => ratio r f) (fun _ x => v r (f x)) := by
  refine ⟨.op (.scale _ (.diff r h)),.op h.weaken,fun _ x hx => ⟨hn x hx,?_⟩⟩
  change (prime r : ℚ) * dp (prime r) (f x) = _
  rw [dp_eq (hp r)]
  unfold v ratio
  have hn' : (prime r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp r).ne_zero
  field_simp

def leaf (w : Word n) : Pair :=
  let y := walk n w.1
  minus (ratio w.2.2 (fun x => step w.2.1 (y x))) (ratio w.2.2 y)

private theorem reading (w : Word n) :
    Represents (n+2) 2 (fun _ => leaf w) (fun _ x => read x w) :=
  (val w.2.2 ((walk_op w.1).branch w.2.1) (fun _ hx => sn _ (walk_ne w.1 hx))).sub
    (val w.2.2 (walk_op w.1).weaken (fun _ hx => walk_ne w.1 hx))

def encode (b : Fin k → ℕ → Pair) : Expr k → ℕ → Pair
  | .lit z, _ => Pair.lit z
  | .var i, a => b i a
  | .add f g, a => (encode b f a).add (encode b g a)
  | .mul f g, a => (encode b f a).mul (encode b g a)

def cost (c : Fin k → ℕ) : Expr k → ℕ
  | .lit _ => 0
  | .var i => c i
  | .add f g | .mul f g => cost c f + cost c g

def equation (b : Fin k → ℕ → Pair) (f : Expr k) (a : ℕ) (x : ℚ) :=
  (encode b f a).num x * x

private theorem reduction {b : Fin k → ℕ → Pair} {c : Fin k → ℕ} {z : ℕ → ℚ → Fin k → ℤ}
    (hb : ∀ i, Represents d (c i) (b i) (fun a x => z a x i)) (f : Expr k) :
    Family d (cost c f + 1) (equation b f) ∧
    ∀ a, (Dense {x | equation b f a x = 0} ↔ ∃ x : ℚ, x ≠ 0 ∧ f.value (z a x) = 0) ∧
      ({x | equation b f a x = 0} = {0} ↔ ¬∃ x : ℚ, x ≠ 0 ∧ f.value (z a x) = 0) := by
  have h : Represents d (cost c f) (encode b f) (fun a x => f.value (z a x)) := by
    induction f with
    | lit m => exact lit m
    | var i => exact hb i
    | add _ _ u v => exact u.add v
    | mul _ _ u v => exact u.mul v
  have hf : Family d (cost c f + 1) (equation b f) := h.num.mul (.op .ident)
  refine ⟨hf,fun a => ?_⟩
  have hd := (classification {0} {cost c f + 1} (fun _ _ => equation b f a)
    (by intro _ _ j hj; rw [Finset.mem_singleton] at hj; subst j; exact hf.hom a)).1
  simp [Solutions,Separated] at hd
  have hz : (∃ x : ℚ, x ≠ 0 ∧ equation b f a x = 0) ↔ ∃ x : ℚ, x ≠ 0 ∧ f.value (z a x) = 0 := by
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    obtain ⟨hn,he⟩ := h.eval a x hx
    simp [equation,he,hn,hx]
  refine ⟨hd.trans hz,?_⟩
  rw [← hz]
  constructor
  · rintro hs ⟨x,hx,hz'⟩
    have hmem : x ∈ {x | equation b f a x = 0} := hz'
    rw [hs] at hmem
    exact hx hmem
  · intro hn
    ext x
    by_cases hx : x = 0
    · simp [hx,equation]
    exact iff_of_false (fun h' => hn ⟨x,hx,h'⟩) hx

def signed (e : Fin (k+1) ↪ Word n) (i : Fin k) (_ : ℕ) := minus (leaf (e i.succ)) (leaf (e 0))

theorem depthTest (e : Fin (k+1) ↪ Word n) (f : Expr k) :
    Family (n+2) (cost (fun _ => 4) f + 1) (equation (signed e) f) ∧
    (Dense {x | equation (signed e) f 0 x = 0} ↔ ∃ z, f.value z = 0) ∧
    ({x | equation (signed e) f 0 x = 0} = {0} ↔ ¬∃ z, f.value z = 0) := by
  obtain ⟨h,g⟩ := reduction (d := n+2) (b := signed e) (c := fun _ => 4) (z := fun _ => data e)
    (fun i => (reading (e i.succ)).sub (reading (e 0))) f
  have he : (∃ x : ℚ, x ≠ 0 ∧ f.value (data e x) = 0) ↔ ∃ z, f.value z = 0 := by
    constructor
    · rintro ⟨x,_,hx⟩; exact ⟨_,hx⟩
    · rintro ⟨z,hz⟩
      obtain ⟨x,hx,h'⟩ := allData e z
      exact ⟨x,hx,by rw [funext h',hz]⟩
  exact ⟨h,(g 0).1.trans he,(g 0).2.trans (not_congr he)⟩

/-- The first argument is a natural parameter. The rest are positive integers. -/
def positiveZero (f : Expr (k+1)) (a : ℕ) :=
  ∃ z : Fin k → ℤ, (∀ i, 0 < z i) ∧ f.value (Fin.cases (a : ℤ) z) = 0

def positive (e : Fin k ↪ Word n) : Fin (k+1) → ℕ → Pair :=
  Fin.cases (fun a : ℕ => Pair.lit a) (fun i _ => (Pair.lit 1).add (leaf (e i)))

def weight : Fin (k+1) → ℕ := Fin.cases 0 (fun _ => 2)

private def inputs (e : Fin k ↪ Word n) (a : ℕ) (x : ℚ) : Fin (k+1) → ℤ :=
  Fin.cases (a : ℤ) (fun i => 1 + read x (e i))

private theorem positiveRep (e : Fin k ↪ Word n) (i : Fin (k+1)) :
    Represents (n+2) (weight i) (positive e i) (fun a x => inputs e a x i) := by
  cases i using Fin.cases with
  | zero =>
    simp only [positive,weight,inputs,Fin.cases_zero]
    refine ⟨?_,?_,fun a _ _ => ⟨one_ne_zero,(mul_one _).symm⟩⟩
    · simpa [Pair.lit] using Family.param (d := n+2)
    · simpa [Pair.lit] using Family.lit (d := n+2) 1
  | succ i =>
    simp only [positive,weight,inputs,Fin.cases_succ]
    exact (lit 1).add (reading (e i))

/-- Fixed operators and assigned degree for the entire parameter family.
The bound counts occurrences, even in separate summands. -/
theorem positiveTest (e : Fin k ↪ Word n) (f : Expr (k+1)) :
    Family (n+2) (cost weight f + 1) (equation (positive e) f) ∧
    ∀ a, (Dense {x | equation (positive e) f a x = 0} ↔ positiveZero f a) ∧
      ({x | equation (positive e) f a x = 0} = {0} ↔ ¬positiveZero f a) := by
  obtain ⟨h,g⟩ := reduction (z := inputs e) (positiveRep e) f
  refine ⟨h,fun a => ?_⟩
  have he : (∃ x : ℚ, x ≠ 0 ∧ f.value (inputs e a x) = 0) ↔ positiveZero f a := by
    constructor
    · rintro ⟨x,hx,h'⟩
      refine ⟨fun i => 1 + read x (e i),fun i => ?_,h'⟩
      exact add_pos_of_pos_of_nonneg one_pos (inc_nonneg (walk_ne (e i).1 hx) _ _)
    · rintro ⟨z,hz,h'⟩
      obtain ⟨x,hx,hread⟩ := prescribe (Function.extend e (fun i => (z i - 1).toNat) (fun _ => 0))
      have eq : (fun i => 1 + read x (e i)) = z := by
        funext i
        rw [hread,e.injective.extend_apply]
        have := hz i
        omega
      exact ⟨x,Nat.cast_ne_zero.mpr hx.ne',by unfold inputs; rw [eq,h']⟩
  exact ⟨(g a).1.trans he,(g a).2.trans (not_congr he)⟩

/-- Transfer any positive-variable representation that fits at this depth. -/
theorem fixedDegreeOfSlots (e : Fin k ↪ Word n) {A : Set ℕ} (f : Expr (k+1))
    (repr : ∀ a, a ∈ A ↔ positiveZero f a) :
    ∃ j : ℕ, 0 < j ∧ ∃ F : ℕ → ℚ → ℚ, Family (n+2) j F ∧
      ∀ a, (Dense {x | F a x = 0} ↔ a ∈ A) ∧ ({x | F a x = 0} = {0} ↔ a ∉ A) := by
  obtain ⟨h,g⟩ := positiveTest e f
  exact ⟨_,Nat.succ_pos _,_,h,fun a =>
    ⟨(g a).1.trans (repr a).symm,(g a).2.trans (not_congr (repr a).symm)⟩⟩

/-- Conditional transfer of a nine-positive-variable representation.
The representation theorem and its computability hypotheses are external. -/
theorem fixedDegree {A : Set ℕ} (f : Expr 10) (sun : ∀ a, a ∈ A ↔ positiveZero f a) :
    ∃ j : ℕ, 0 < j ∧ ∃ F : ℕ → ℚ → ℚ, Family 4 j F ∧
      ∀ a, (Dense {x | F a x = 0} ↔ a ∈ A) ∧ ({x | F a x = 0} = {0} ↔ a ∉ A) :=
  fixedDegreeOfSlots (slots (n := 2) (by decide)) f sun

end ArithmeticDerivative.HigherOperators.Branching.Level
