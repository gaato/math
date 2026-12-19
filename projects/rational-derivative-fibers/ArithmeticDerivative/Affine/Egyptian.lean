module

public import ArithmeticDerivative.Affine.Giuga
public import NumberTheory.Reciprocals.Egyptian

/-!
# Primary pseudoperfect numbers and the negative unit offset
-/

@[expose] public section
namespace ArithmeticDerivative

open NumberTheory

variable {n : ℕ}

theorem squarefree_offset {a : ℕ} (he : D n + 1 = a*n) : Squarefree n := by
  rw [← coprime_D_iff_squarefree]
  refine Nat.coprime_of_dvd fun p hp hd hv => hp.not_dvd_one ?_
  rw [Nat.dvd_add_iff_right hv,he]
  exact dvd_mul_of_dvd_right hd _

theorem primary_iff : PrimaryPseudoperfect n ↔ 1 < n ∧ D n + 1 = n := by
  constructor
  · intro h
    rw [D_eq_reciprocalNumerator h.2.1]
    exact primary_iff_numerator.mp h
  rintro ⟨hn,he⟩
  have hs := squarefree_offset (a := 1) (n := n) (by rwa [one_mul])
  rw [D_eq_reciprocalNumerator hs] at he
  exact primary_iff_numerator.mpr ⟨hn,he⟩

end ArithmeticDerivative
