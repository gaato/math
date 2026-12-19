module

public import ArithmeticDerivative.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The free differential of the positive integers

The zero convention is forced by the rule at 0*0. No primitivity,
torsion-freeness, or boundedness assumption on the target is used.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Generalized
open Nat

abbrev Forms := Nat.Primes →₀ ℤ

def coeff (n p : ℕ) : ℤ := ↑(n.factorization p * (n / p))

def differential (n : ℕ) : Forms :=
  (Finsupp.onFinset n.primeFactors (coeff n) (by
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact fun hz => hp (by simp [coeff,hz]))).subtypeDomain Nat.Prime

theorem coordinate (n : ℕ) (p : Nat.Primes) :
    differential n p = coeff n p.val := rfl

@[simp] theorem zero : differential 0 = 0 := by
  ext p
  simp [coordinate,coeff]

@[simp] theorem one : differential 1 = 0 := by
  ext p
  simp [coordinate,coeff]

theorem prime (p : Nat.Primes) : differential p.val = Finsupp.single p 1 := by
  ext q
  rw [coordinate,coeff,p.2.factorization,Finsupp.single_apply,Finsupp.single_apply]
  by_cases h : q = p
  · subst q
    simp [Nat.div_self p.2.pos]
  · have hv : q.val ≠ p.val := fun he => h (Subtype.ext he)
    have h' := Ne.symm h
    have hv' := Ne.symm hv
    simp [*]

private theorem contribution (a b p : ℕ) :
    a.factorization p * (a*b/p) = b * (a.factorization p * (a/p)) := by
  by_cases hd : p ∣ a
  · rw [Nat.mul_comm a b,Nat.mul_div_assoc b hd]
    ring
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

def Leibniz {M : Type*} [AddCommGroup M] (D : ℕ → M) : Prop :=
  ∀ a b : ℕ, D (a*b) = b • D a + a • D b

theorem rule : Leibniz differential := by
  intro a b
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  ext p
  change coeff (a*b) p.val = b • coeff a p.val + a • coeff b p.val
  have he : (a*b).factorization p.val = a.factorization p.val + b.factorization p.val := by
    rw [Nat.factorization_mul ha hb]
    rfl
  simp only [coeff,he,add_mul,nsmul_eq_mul]
  rw [contribution, Nat.mul_comm a b, contribution]
  push_cast
  ring

variable {M : Type*} [AddCommGroup M]

def extend (w : Nat.Primes → M) (n : ℕ) : M :=
  Finsupp.linearCombination ℤ w (differential n)

theorem extend_rule (w : Nat.Primes → M) : Leibniz (extend w) := by
  intro a b
  simp only [extend,rule a b,map_add,map_nsmul]

@[simp] theorem at_prime (w : Nat.Primes → M) (p : Nat.Primes) :
    extend w p.val = w p := by simp [extend,prime]

theorem unique {f g : ℕ → M} (hf : Leibniz f) (hg : Leibniz g)
    (h : ∀ p : Nat.Primes, f p.val = g p.val) : f = g := by
  funext n
  induction n using Nat.recOnMul with
  | zero =>
    have h0 (d : ℕ → M) (hd : Leibniz d) : d 0 = 0 := by simpa using hd 0 0
    rw [h0 f hf,h0 g hg]
  | one =>
    have h1 (d : ℕ → M) (hd : Leibniz d) : d 1 = 0 := by
      have ht : d 1 = d 1 + d 1 := by simpa using hd 1 1
      exact add_left_cancel ((add_zero (d 1)).trans ht).symm
    rw [h1 f hf,h1 g hg]
  | prime p hp => exact h ⟨p,hp⟩
  | mul a b ha hb => rw [hf, hg, ha, hb]

/-- The universal property includes targets with torsion. -/
theorem universal {D : ℕ → M} (hD : Leibniz D) :
    ∃! f : Forms →ₗ[ℤ] M, ∀ n, f (differential n) = D n := by
  let w : Nat.Primes → M := fun p => D p.val
  have he : extend w = D := unique (extend_rule w) hD (fun p => at_prime w p)
  refine ⟨Finsupp.linearCombination ℤ w,fun n => congrFun he n,?_⟩
  intro f hf
  apply Finsupp.lhom_ext
  intro p z
  have hp := hf p.val
  rw [prime] at hp
  unfold w
  rw [Finsupp.linearCombination_single, ← hp]
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem ordinary (n : ℕ) :
    extend (fun _ => (1:ℤ)) n = ArithmeticDerivative.D n := by
  have hr : Leibniz (fun n => (ArithmeticDerivative.D n : ℤ)) := by
    intro a b
    simp only [ArithmeticDerivative.D_mul,Nat.cast_add,Nat.cast_mul,nsmul_eq_mul]
    ring
  exact congrFun (unique (extend_rule _) hr (fun p => by
    rw [at_prime,ArithmeticDerivative.D_prime p.2,Nat.cast_one])) n

end ArithmeticDerivative.Generalized
