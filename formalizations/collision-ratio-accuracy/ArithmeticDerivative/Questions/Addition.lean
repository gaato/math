module

public import ArithmeticDerivative.Questions.Addition.Radical
public import ArithmeticDerivative.Questions.Progressions

/-!
# Primitive additivity and consecutive values

A common factor cancels out of the addition equation. The edge a = 1
of the resulting primitive problem is exactly the neighbour problem.
The two proposed upper bounds on runs below are propositions.
-/

@[expose] public section
namespace ArithmeticDerivative

def UnboundedPrimitiveSums : Prop :=
  ∀ N : ℕ, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧ PreservesSum a b

def UnboundedEqualNeighbours : Prop := ∀ N : ℕ, ∃ n > N, D n = D (n+1)

/-- Candidate classification of the positive steps of size one above the input 1. -/
def UniqueUnitRise : Prop := ∀ n : ℕ, 1 < n → D (n+1) = D n + 1 → n = 9

/-- Equal values at three consecutive inputs, with no scaling, may be impossible. -/
def NoFlatTriple : Prop := ∀ n : ℕ, 0 < n → ¬ Run n 3 0

variable {a b n k : ℕ}

theorem preservesSum_scale {c : ℕ} (hc : 0 < c) :
    PreservesSum (c*a) (c*b) ↔ PreservesSum a b := by
  unfold PreservesSum
  rw [← mul_add, D_mul, D_mul, D_mul, mul_add (D c), add_add_add_comm (D c * a),
    ← mul_add c, add_right_inj, Nat.mul_left_cancel_iff hc]

theorem preservesSum_reduce (ha : 0 < a) :
    PreservesSum a b ↔ PreservesSum (a / a.gcd b) (b / a.gcd b) := by
  have hg := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left a b) ha
  rw [← preservesSum_scale (a := a / a.gcd b) (b := b / a.gcd b) hg,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left a b), Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]

theorem preservesSum_one : PreservesSum n 1 ↔ D n = D (n+1) := by
  simp [PreservesSum, eq_comm]

theorem UnboundedEqualNeighbours.primitive (h : UnboundedEqualNeighbours) :
    UnboundedPrimitiveSums := by
  intro N
  obtain ⟨n,hn,he⟩ := h N
  exact ⟨n,1,by omega,by decide,Nat.coprime_one_right _,by omega,preservesSum_one.mpr he⟩

theorem flat_iff : Run n 3 0 ↔ PreservesSum n 1 ∧ PreservesSum (n+1) 1 := by
  rw [preservesSum_one, preservesSum_one, show n+1+1 = n+2 from rfl]
  constructor
  · intro h
    have h₁ := h 1 (by decide)
    have h₂ := h 2 (by decide)
    omega
  rintro ⟨he,hf⟩ i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp_all only [add_zero, zero_mul]

theorem NoFlatTriple.longest (h : NoFlatTriple) :
    IsGreatest {k | ∃ n : ℕ, 1 < n ∧ Run n k 0} 2 := by
  constructor
  · refine ⟨777, by decide, ?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide +kernel
  rintro k ⟨n,hn,hr⟩
  by_contra! hlt
  exact h n (by omega) fun i hi => hr i (by omega)

theorem UniqueUnitRise.longest (h : UniqueUnitRise) :
    IsGreatest {k | ∃ n : ℕ, 1 < n ∧ Run n k 1} 2 := by
  constructor
  · refine ⟨9, by decide, ?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide +kernel
  rintro k ⟨n,hn,hr⟩
  by_contra! hlt
  have h₁ := hr 1 (by omega)
  have h₂ := hr 2 (by omega)
  have := h n hn (by omega)
  have := h (n+1) (by omega) (by rw [show n+1+1 = n+2 from rfl]; omega)
  omega

end ArithmeticDerivative
