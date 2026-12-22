module

public import NumberTheory.Counting.RadicalValues.Layers
public import NumberTheory.Counting.PowerNeighbours.Moduli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding a small-radical count by three fibre estimates
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset
open scoped Classical

open UniqueFactorizationMonoid PowerNeighbours

variable {K D n : ℕ}

def hits (f : ℕ → ℕ) (K : ℕ) := (Icc 1 (K^3)).filter fun n =>
  n^2 ≤ f n ∧ f n ≤ K^5 ∧ radical (f n) ≤ K^2

def squares (f : ℕ → ℕ) (K r : ℕ) := (Icc 1 (K^3)).filter fun n =>
  ∃ b : ℕ, f n = r*b^2

def powers (f : ℕ → ℕ) (T k e : ℕ) :=
  (Icc 1 T).filter fun n => ∃ z : ℕ, f n = k*z^e

def cubeFibre (f : ℕ → ℕ) (K k : ℕ) := powers f (K^3) k 3

def congruences (f : ℕ → ℕ) (K m : ℕ) :=
  (Icc 1 (K*m / radical m)).filter fun n => m ∣ f n

def moduli (K : ℕ) := (Icc 1 (K^5)).filter fun m => radical m ≤ K

def squareParts (K : ℕ) := (Icc 1 K).filter Squarefree

theorem cover (f : ℕ → ℕ) (K : ℕ) :
    hits f K ⊆ (squareParts K).biUnion (squares f K) ∪
      (moduli K).biUnion (cubeFibre f K) ∪ (moduli K).biUnion (congruences f K) := by
  intro n hn
  obtain ⟨hi,hl,hu,hr⟩ := mem_filter.mp hn
  have hp : 0 < n := (mem_Icc.mp hi).1
  have hx : 0 < f n := lt_of_lt_of_le (by positivity) hl
  rw [mem_union,mem_union]
  rcases split hx hr hu with ⟨r,b,hr,hk,hs,he⟩|⟨k,t,hp,hk,he⟩|⟨m,hm,hd,hk,he⟩
  · exact Or.inl (Or.inl (mem_biUnion.mpr ⟨r,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hr,hk⟩,hs⟩,mem_filter.mpr ⟨hi,b,he⟩⟩))
  · have hd : k ∣ f n := ⟨_,he⟩
    exact Or.inl (Or.inr (mem_biUnion.mpr ⟨k,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hp,(Nat.le_of_dvd hx hd).trans hu⟩,hk⟩,mem_filter.mpr ⟨hi,t,he⟩⟩))
  have hh : n * radical m ≤ K*m := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow]
    exact (Nat.mul_le_mul_right _ hl).trans he
  exact Or.inr (mem_biUnion.mpr ⟨m,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hm,(Nat.le_of_dvd hx hd).trans hu⟩,hk⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,(Nat.le_div_iff_mul_le (Nat.radical_pos m)).mpr hh⟩,hd⟩⟩)

/-- In the congruence count the length of the interval depends on m. -/
structure Estimates (f : ℕ → ℕ) (K D : ℕ) : Prop where
  square : ∀ r ∈ squareParts K, (squares f K r).card ≤ D
  cube : ∀ k ∈ moduli K, (cubeFibre f K k).card ≤ D
  residue : ∀ m ∈ moduli K, (congruences f K m).card * radical m ≤ K*D

theorem union_cost {A : ℕ} {S : Finset ℕ} {s : ℕ → Finset ℕ} (sub : S ⊆ Icc 1 (A^4))
    (h : ∀ m ∈ S, (s m).card * radical m ≤ K*D) :
    ((S.biUnion s).card:ℝ) ≤ K*D*mass A := by
  apply (Nat.cast_le.mpr (card_biUnion_le (s := S) (t := s))).trans
  rw [Nat.cast_sum,mass,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (f := fun m => (K:ℝ)*D*(↑(radical m : ℕ):ℝ)⁻¹) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro m hmem
  have := Nat.radical_pos m
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact_mod_cast h m hmem

private theorem cost {s : ℕ → Finset ℕ} (hK : 0 < K)
    (h : ∀ m ∈ moduli K, (s m).card * radical m ≤ K*D) :
    (((moduli K).biUnion s).card:ℝ) ≤ K*D*mass (K^2) := by
  apply union_cost _ h
  rw [← pow_mul]
  exact (filter_subset ..).trans (Icc_subset_Icc_right (Nat.pow_le_pow_right hK (by decide)))

/-- The only additional loss is a partial sum of inverse radicals. -/
theorem Estimates.bound {f : ℕ → ℕ} (h : Estimates f K D) (hK : 0 < K) :
    ((hits f K).card:ℝ) ≤ K*D*(1+2*mass (K^2)) := by
  let S := (squareParts K).biUnion (squares f K)
  let T := (moduli K).biUnion (cubeFibre f K)
  let U := (moduli K).biUnion (congruences f K)
  have hs : S.card ≤ K*D := by
    apply (card_biUnion_le_card_mul _ _ _ h.square).trans
    exact Nat.mul_le_mul_right _ ((card_filter_le ..).trans (by simp))
  have ht : (T.card:ℝ) ≤ K*D*mass (K^2) :=
    cost hK fun k hk => (Nat.mul_le_mul (h.cube k hk) (mem_filter.mp hk).2).trans_eq (mul_comm ..)
  have hu : (U.card:ℝ) ≤ K*D*mass (K^2) := cost hK h.residue
  have hb : (hits f K).card ≤ K*D + T.card + U.card :=
    (card_le_card (cover f K)).trans ((card_union_le ..).trans
      (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_right hs _)) le_rfl))
  apply (Nat.cast_le.mpr hb).trans
  push_cast
  linarith

end NumberTheory.Counting.RadicalValues
