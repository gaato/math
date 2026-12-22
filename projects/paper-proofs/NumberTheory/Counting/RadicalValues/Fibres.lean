module

public import NumberTheory.Counting.RadicalValues.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction to square fibres, cube fibres and residue classes
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset
open scoped Classical

open UniqueFactorizationMonoid

variable {f : ℕ → ℕ} {K D m : ℕ}

/-- Only residue classes of roots are needed. For polynomials these
are the usual roots modulo m. -/
def classes (f : ℕ → ℕ) (m : ℕ) :=
  (range m).filter fun r => ∃ n : ℕ, n % m = r ∧ m ∣ f n

/-- A finite version of the three bounds used for polynomial values.
Cube coefficients have radical at most K and can be as large as K⁵. -/
structure FibreBounds (f : ℕ → ℕ) (K D : ℕ) : Prop where
  square : ∀ r ∈ squareParts K, (squares f K r).card ≤ D
  cube : ∀ k ∈ moduli K, (cubeFibre f K k).card ≤ D
  residue : ∀ m ∈ moduli K, (classes f m).card ≤ D

theorem congruence_bound (hp : 0 < m) (hr : radical m ≤ K) :
    (congruences f K m).card * radical m ≤ K*(2*(classes f m).card) := by
  have hrad := Nat.radical_pos m
  have hv : (congruences f K m).card ≤
      ((range (K / radical m + 1)) ×ˢ classes f m).card := by
    apply card_le_card_of_injOn (fun n => (n/m,n%m))
    · intro n hn
      obtain ⟨hw,hd⟩ := mem_filter.mp hn
      have hl : n * radical m ≤ K*m :=
        (Nat.le_div_iff_mul_le hrad).mp (mem_Icc.mp hw).2
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_div_iff_mul_le hrad).mpr ?_)),mem_filter.mpr
          ⟨mem_range.mpr (Nat.mod_lt _ hp),n,rfl,hd⟩⟩
      apply le_of_mul_le_mul_right _ hp
      rw [mul_right_comm]
      exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self n m)).trans hl
    intro n _ p _ he
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    exact (Nat.div_add_mod n m).symm.trans (by rw [he₁,he₂,Nat.div_add_mod])
  rw [card_product,card_range] at hv
  apply (Nat.mul_le_mul_right _ hv).trans
  rw [mul_right_comm]
  have hq : (K / radical m + 1) * radical m ≤ K*2 := by
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self K (radical m)
    omega
  exact (Nat.mul_le_mul_right _ hq).trans_eq (mul_assoc ..)

theorem FibreBounds.estimates (h : FibreBounds f K D) :
    Estimates f K (2*D) where
  square r hr := (h.square r hr).trans (by omega)
  cube k hk := (h.cube k hk).trans (by omega)
  residue m hm := by
    obtain ⟨hi,hr⟩ := mem_filter.mp hm
    exact (congruence_bound (mem_Icc.mp hi).1 hr).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h.residue m hm)))

/-- With subpower bounds for individual fibres and residue classes,
`Controlled.uniform` applies with the same exponent threshold. -/
theorem controlled_of_fibres
    (h : ∀ σ : ℝ, 0 < σ → ∃ A : ℝ, 0 < A ∧ ∀ K : ℕ, 0 < K →
      ∃ D : ℕ, (D:ℝ) ≤ A * (K:ℝ)^σ ∧ FibreBounds f K D) :
    Controlled f := by
  intro σ hσ
  obtain ⟨A,hA,ha⟩ := h σ hσ
  refine ⟨2*A,by positivity,fun K hK => ?_⟩
  obtain ⟨D,hD,hf⟩ := ha K hK
  exact ⟨2*D,by push_cast; linarith,hf.estimates⟩

end NumberTheory.Counting.RadicalValues
