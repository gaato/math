module

public import ArithmeticDerivative.Basic

/-!
# Consecutive affine runs

Parity and coprimality for the ordinary derivative, shared by the
progression and collision arguments.
-/

@[expose] public section
namespace ArithmeticDerivative

variable {n : ℕ}

/-- An affine run on consecutive arguments, including constant and rising runs. -/
def Run (n k t : ℕ) : Prop := ∀ i : ℕ, i < k → D (n+i) = D n + t*i

/-- The derivatives at two successive even numbers have opposite parities. -/
theorem Collision.odd_of_progression (h : D n + D (n + 2) = 2 * D (n + 1)) : n % 2 = 1 := by
  by_contra hn
  obtain ⟨m, rfl⟩ : 2 ∣ n := by omega
  rw [show 2 * m + 2 = 2 * (m + 1) by omega,
    D_prime_mul Nat.prime_two, D_prime_mul Nat.prime_two] at h
  omega

namespace Collision

/-- Both drops have the same nonnegative integer size. Addition here avoids
truncated subtraction when the derivative is increasing. -/
structure EqualDrops (n k : ℕ) : Prop where
  left : D n = D (n + 1) + k
  right : D (n + 1) = D (n + 2) + k

theorem EqualDrops.odd {k : ℕ} (h : EqualDrops n k) : n % 2 = 1 := by
  obtain ⟨hl,hr⟩ := h
  exact odd_of_progression (by omega)

end Collision

namespace Run

theorem flat_odd (h : Run n 3 0) : n % 2 = 1 := by
  apply Collision.odd_of_progression
  simp only [h 1 (by decide), h 2 (by decide), zero_mul, add_zero, two_mul]

theorem flat_gt_one (h : Run n 3 0) : 1 < n := by
  have := h.flat_odd
  by_contra! hn
  have he := h 1 (by decide)
  rw [show n = 1 by omega] at he
  exact absurd he (by decide +kernel)

theorem flat_value (h : Run n 3 0) : 1 < D n := by
  have := h.flat_gt_one
  have := h.flat_odd
  obtain ⟨v,hv⟩ : 2 ∣ n+1 := by omega
  have he := h 1 (by decide)
  rw [hv, D_prime_mul Nat.prime_two] at he
  omega

theorem flat_coprime (h : Run n 3 0) {i j : ℕ} (hi : i < j) (hj : j < 3) :
    (n+i).Coprime (n+j) := by
  rcases (show j = i+1 ∨ i = 0 ∧ j = 2 by omega) with rfl | ⟨rfl, rfl⟩
  · rw [← add_assoc]
    simp
  rw [Nat.add_zero,Nat.coprime_self_add_right,Nat.coprime_two_right,Nat.odd_iff]
  exact h.flat_odd

end Run
end ArithmeticDerivative
