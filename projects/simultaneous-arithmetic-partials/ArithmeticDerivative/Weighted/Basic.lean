module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Generalized arithmetic derivatives of rational numbers

A weight is a function from naturals to integers, evaluated only at primes.
We extend the logarithmic derivative to zero by the value zero.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Weighted

def primes (x : ℚ) : Finset ℕ := x.num.natAbs.primeFactors ∪ x.den.primeFactors

theorem prime_mem {x : ℚ} {p : ℕ} (hp : p ∈ primes x) : p.Prime := by
  rcases Finset.mem_union.mp hp with h | h <;> exact (Nat.mem_primeFactors.mp h).1

theorem val_out {p : ℕ} (hp : p.Prime) {x : ℚ} (hn : p ∉ primes x) :
    padicValRat p x = 0 := by
  have hz (n : ℕ) (h : p ∉ n.primeFactors) : multiplicity p n = 0 := by
    rw [Nat.multiplicity_eq_zero_iff]
    by_cases he : n = 0
    · exact Or.inr (Or.inl he)
    exact Or.inr (Or.inr fun hd => h (Nat.mem_primeFactors.mpr ⟨hp, hd, he⟩))
  rw [padicValRat_def, padicValInt, hz _ (fun hh => hn (Finset.mem_union_left _ hh)),
    hz _ (fun hh => hn (Finset.mem_union_right _ hh))]
  simp

def L (f : ℕ → ℤ) (x : ℚ) : ℚ :=
  ∑ p ∈ primes x, (padicValRat p x : ℚ) * f p / p

def D (f : ℕ → ℤ) (x : ℚ) : ℚ := x * L f x

def H (f : ℕ → ℤ) : Set ℚ := {a | ∃ x : ℚ, x ≠ 0 ∧ L f x = a}

variable {f : ℕ → ℤ} {x y : ℚ}

@[simp] theorem L_zero (f : ℕ → ℤ) : L f 0 = 0 := by simp [L]
@[simp] theorem D_zero (f : ℕ → ℤ) : D f 0 = 0 := by simp [D]
@[simp] theorem L_one (f : ℕ → ℤ) : L f 1 = 0 := by simp [L]
@[simp] theorem L_neg (f : ℕ → ℤ) (x : ℚ) : L f (-x) = L f x := by simp [L, primes]

theorem L_congr (x : ℚ) {g : ℕ → ℤ} (h : ∀ p ∈ primes x, f p = g p) : L f x = L g x :=
  Finset.sum_congr rfl fun p hp => by rw [h p hp]

theorem L_expand {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (hx : ∀ p ∈ primes x, p ∉ S → f p = 0) :
    L f x = ∑ p ∈ S, (padicValRat p x : ℚ) * f p / p := by
  unfold L
  calc
    _ = ∑ p ∈ (primes x ∪ S), (padicValRat p x : ℚ) * f p / p := by
      refine Finset.sum_subset Finset.subset_union_left ?_
      intro p hp hn
      simp [val_out (hs p ((Finset.mem_union.mp hp).resolve_left hn)) hn]
    _ = _ := by
      symm
      refine Finset.sum_subset Finset.subset_union_right ?_
      intro p hp hn
      simp [hx p ((Finset.mem_union.mp hp).resolve_right hn) hn]

theorem L_prime (f : ℕ → ℤ) {p : ℕ} (hp : p.Prime) : L f p = (f p : ℚ) / p := by
  simp [L, primes, hp.primeFactors, -padicValRat.of_nat, padicValRat.self hp.one_lt]

theorem D_prime (f : ℕ → ℤ) {p : ℕ} (hp : p.Prime) : D f p = (f p : ℚ) := by
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [D, L_prime f hp, mul_div_cancel₀ _ hn]

theorem L_mul (f : ℕ → ℤ) (hx : x ≠ 0) (hy : y ≠ 0) : L f (x*y) = L f x + L f y := by
  let S := primes (x*y) ∪ primes x ∪ primes y
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime := by
    simp only [S, Finset.mem_union] at hp
    rcases hp with (h | h) | h <;> exact prime_mem h
  rw [L_expand hs (fun p hp hn => False.elim (hn (by simp [S, hp]))),
      L_expand (x := x) hs (fun p hp hn => False.elim (hn (by simp [S, hp]))),
      L_expand (x := y) hs (fun p hp hn => False.elim (hn (by simp [S, hp]))),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  let : Fact p.Prime := ⟨hs p hp⟩
  rw [padicValRat.mul hx hy, Int.cast_add, add_mul, add_div]

theorem D_mul (f : ℕ → ℤ) (x y : ℚ) : D f (x * y) = y * D f x + x * D f y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  unfold D
  rw [L_mul f hx hy]
  ring

theorem L_div (f : ℕ → ℤ) (hx : x ≠ 0) (hy : y ≠ 0) : L f (x/y) = L f x - L f y := by
  have hh := L_mul f (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at hh
  exact eq_sub_of_add_eq hh.symm

theorem L_zpow (f : ℕ → ℤ) (hx : x ≠ 0) (k : ℤ) : L f (x^k) = k * L f x := by
  have aux (n : ℕ) : L f (x^n) = n * L f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, L_mul f (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]
  cases k with
  | ofNat n => simpa using aux n
  | negSucc n =>
    have h := L_div f (by decide : (1 : ℚ) ≠ 0) (pow_ne_zero (n+1) hx)
    rw [one_div, aux, L_one] at h
    simp [zpow_negSucc, h]
    ring

/-- A nonzero target has a preimage exactly when its slope has one
under the map t ↦ t + L(t) on nonzero logarithmic slopes. -/
theorem hit_iff (f : ℕ → ℤ) (hy : y ≠ 0) :
    (∃ x, D f x = y) ↔ ∃ t ∈ H f, t ≠ 0 ∧ t + L f t = L f y := by
  constructor
  · rintro ⟨x, rfl⟩
    unfold D at hy ⊢
    obtain ⟨hx, ht⟩ := mul_ne_zero_iff.mp hy
    exact ⟨L f x, ⟨x, hx, rfl⟩, ht, (L_mul f hx ht).symm⟩
  · rintro ⟨t, _, ht, he⟩
    refine ⟨y/t, ?_⟩
    rw [D, L_div f hy ht, ← he, add_sub_cancel_right, div_mul_cancel₀ _ ht]

theorem surjective_iff (f : ℕ → ℤ) :
    Function.Surjective (D f) ↔ ∀ a ∈ H f, ∃ t ∈ H f, t ≠ 0 ∧ t + L f t = a := by
  constructor
  · rintro hd _ ⟨y, hy, rfl⟩
    exact (hit_iff f hy).mp (hd y)
  · intro h y
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy]⟩
    exact (hit_iff f hy).mpr (h _ ⟨y, hy, rfl⟩)

end ArithmeticDerivative.Weighted
