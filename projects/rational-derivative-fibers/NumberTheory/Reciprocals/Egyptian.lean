module

public import NumberTheory.Reciprocals.Congruences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Egyptian fractions and Erdős problem 313
-/

@[expose] public section
namespace NumberTheory

open Finset

variable {n m : ℕ} {s : Finset ℕ}

def Egyptian (m : ℕ) (s : Finset ℕ) : Prop :=
  1 < m ∧ s.Nonempty ∧ PrimeSet s ∧ S s = 1 - 1 / m

def Erdos313 : Prop := {z : ℕ × Finset ℕ | Egyptian z.1 z.2}.Infinite

theorem Egyptian.identify (h : Egyptian m s) :
    m = ∏ p ∈ s, p ∧ PrimaryPseudoperfect m := by
  obtain ⟨hm,_,hs,he⟩ := h
  let n := ∏ p ∈ s, p
  have hsq : Squarefree n := hs.squarefree_prod
  have hm0 : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have ht : (m:ℚ)*reciprocalNumerator n + n = (m:ℚ)*n := by
    rw [show (reciprocalNumerator n:ℚ) = n * S s from hs.scaled_prod,he]
    field_simp
    ring
  have h₁ : m * reciprocalNumerator n + n = m*n := by exact_mod_cast ht
  have h₂ : reciprocalNumerator n ≤ n :=
    Nat.le_of_mul_le_mul_left (by omega : m*reciprocalNumerator n ≤ m*n) (by omega)
  have hd : m * (n-reciprocalNumerator n) = n := by rw [Nat.mul_sub]; omega
  have hc : (n-reciprocalNumerator n).Coprime n := (Nat.coprime_self_sub_left h₂).mpr
    (coprime_reciprocalNumerator hsq).symm
  have h₃ := hc.eq_one_of_dvd ⟨m,(mul_comm ..).trans hd |>.symm⟩
  rw [h₃,mul_one] at hd
  exact ⟨hd,primary_iff_numerator.mpr ⟨hm,by rw [hd]; omega⟩⟩

theorem egyptian_iff :
    Egyptian m s ↔ PrimaryPseudoperfect m ∧ s = m.primeFactors := by
  constructor
  · intro h
    obtain ⟨he,hm⟩ := h.identify
    exact ⟨hm,by rw [he,Nat.primeFactors_prod h.2.2.1]⟩
  rintro ⟨⟨hm,hs,he⟩,rfl⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hm.ne'
  exact ⟨hm,⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,hs.ne_zero⟩⟩,primeSet_factors _,by linarith⟩

theorem erdos313_iff : Erdos313 ↔ InfinitePrimary := by
  have he : {z : ℕ × Finset ℕ | Egyptian z.1 z.2} =
      (fun n : ℕ => (n,n.primeFactors)) '' {n | PrimaryPseudoperfect n} := by
    ext ⟨m,s⟩
    simp [egyptian_iff,eq_comm]
  rw [Erdos313,he]
  exact ⟨Set.Infinite.of_image _,Set.Infinite.image (fun _ _ _ _ h => congrArg Prod.fst h)⟩

end NumberTheory
