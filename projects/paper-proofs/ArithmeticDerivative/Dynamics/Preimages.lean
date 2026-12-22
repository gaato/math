module

public import ArithmeticDerivative.Basic

/-!
# Finite inverse images away from one

The inequality 4 n ≤ D(n)^2 bounds the preimages of every value above
one. The resulting finite set computes the entire fiber with a proof of
completeness. Prime pairs and triples give useful families of preimages.
-/

@[expose] public section
namespace ArithmeticDerivative

/-- A sharp lower bound for the derivative of a composite, in squared form. -/
theorem four_mul_le_D_sq {n : ℕ} (h : 1 < D n) : 4 * n ≤ D n ^ 2 := by
  have hn : n ≠ 1 := by rintro rfl; simp at h
  obtain ⟨p, hp, a, rfl⟩ := Nat.exists_prime_and_dvd hn
  have ha : 1 < a := by
    by_contra! he
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> simp [D_prime hp] at h
  have h₁ : a + p ≤ D (p * a) := by
    rw [D_prime_mul hp]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right p (D_pos ha)) a
  refine le_trans ?_ (Nat.pow_le_pow_left h₁ 2)
  suffices (4 : ℤ) * (p * (a : ℤ)) ≤ ((a : ℤ) + p) ^ 2 by exact_mod_cast this
  nlinarith [sq_nonneg ((a : ℤ) - p)]

/-- For a > 1 the search ends at floor(a² / 4). The value a = 1 has
infinitely many preimages and must be handled separately. -/
def preimages (a : ℕ) (_ha : 1 < a) : Finset ℕ :=
  (Finset.range (a ^ 2 / 4 + 1)).filter fun n => D n = a

theorem mem_preimages {a n : ℕ} (ha : 1 < a) : n ∈ preimages a ha ↔ D n = a := by
  rw [preimages, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  subst a
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    (by rw [mul_comm]; exact four_mul_le_D_sq ha))

theorem finite_preimages {a : ℕ} (ha : 1 < a) : Set.Finite {n : ℕ | D n = a} := by
  exact (preimages a ha).finite_toSet.subset fun _ hn => (mem_preimages ha).mpr hn

theorem D_prime_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : D (p * q) = p + q := by
  rw [D_prime_mul hp, D_prime hq, mul_one, add_comm]

theorem D_prime_triple {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    D (p * q * r) = p * q + p * r + q * r := by
  rw [D_mul, D_prime_pair hp hq, D_prime hr]
  ring

/-- Ufnarovski and Åhlander (2003), Conjecture 5. -/
def EvenPreimages : Prop := ∀ b : ℕ, 1 < b → ∃ n : ℕ, 0 < n ∧ D n = 2 * b

/-- Conjecture 6, the binary Goldbach conjecture. -/
def Goldbach : Prop :=
  ∀ b : ℕ, 1 < b → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * b

/-- Conjecture 7. Excluding a ≤ 1 leaves the infinitude question unchanged. -/
def EveryFiberSize : Prop :=
  ∀ m : ℕ, Set.Infinite {a : ℕ | ∃ ha : 1 < a, (preimages a ha).card = m}

theorem Goldbach.evenPreimages (h : Goldbach) : EvenPreimages := by
  intro b hb
  obtain ⟨p, q, hp, hq, he⟩ := h b hb
  exact ⟨p * q, Nat.mul_pos hp.pos hq.pos, (D_prime_pair hp hq).trans he⟩

end ArithmeticDerivative
