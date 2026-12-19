module

public import Mathlib.Data.Nat.ModEq
public import NumberTheory.Distribution.Counting
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting blocks with incompatible residue patterns
-/

@[expose] public section
namespace NumberTheory.ResiduePatterns

open NumberTheory NumberTheory.Distribution
open Finset
variable {S X : Finset ℕ} {p d : ℕ}

/-- Inside a common progression, exclude one of two residue patterns
at each marked prime. The excluded pattern may depend on the progression. -/
def Separated (X : Finset ℕ) (p : ℕ) : Prop :=
  ∀ n ∈ X, ∀ m ∈ X, p ∣ n → ¬p^2 ∣ n → ¬m ≡ 1 [MOD p]

private theorem local_bound (hp : 1 < p) (h : Separated X p) :
    (X.image (· % p^2)).card ≤ p^2 - (p-1) := by
  have he : ∃ δ ≤ 1, ∀ n ∈ X, ∀ j ∈ Ico 1 p, n%p^2 ≠ j*p+δ := by
    by_cases hv : ∃ m ∈ X, m ≡ 1 [MOD p]
    · obtain ⟨m,hm,ht⟩ := hv
      refine ⟨0,by decide,fun n hn j hj he => h n hn m hm ?_ ?_ ht⟩
      · rw [add_zero] at he
        have hd : p ∣ n % p^2 := he.symm ▸ dvd_mul_left _ _
        exact ((Nat.mod_modEq n (p^2)).dvd_iff (dvd_pow_self p (by decide : 2 ≠ 0))).mp hd
      intro hd
      rw [Nat.mod_eq_zero_of_dvd hd] at he
      have := (mem_Ico.mp hj).1
      have : 0 < j*p := by positivity
      omega
    refine ⟨1,le_rfl,fun n hn j _ he => hv ⟨n,hn,?_⟩⟩
    apply (Nat.mod_modEq n (p^2)).symm.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0)) |>.trans
    rw [he]
    simp [Nat.ModEq]
  obtain ⟨δ,hδ,h⟩ := he
  let Y := (Ico 1 p).image fun j => j*p+δ
  have hY : Y.card = p-1 := by
    unfold Y
    rw [card_image_of_injective]
    · exact Nat.card_Ico 1 p
    intro j k he
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (Nat.add_right_cancel he)
  have hd : Disjoint (X.image (· % p^2)) Y := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,he⟩ := mem_image.mp hb
    exact h n hn j hj he.symm
  have hs : X.image (· % p^2) ∪ Y ⊆ range (p^2) := by
    intro n hn
    rcases mem_union.mp hn with hm|hm
    · obtain ⟨a,_,rfl⟩ := mem_image.mp hm
      exact mem_range.mpr (Nat.mod_lt _ (by positivity))
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact mem_range.mpr (by nlinarith [Nat.mul_le_mul_right p (mem_Ico.mp hj).2])
  have := card_le_card hs
  rw [card_union_of_disjoint hd,hY,card_range] at this
  omega

def period (S : Finset ℕ) : ℕ := ∏ p ∈ S, p^2
def capacity (S : Finset ℕ) : ℕ := ∏ p ∈ S, (p^2-(p-1))

theorem separated_bound (hS : ∀ p ∈ S, Nat.Prime p) (h : ∀ p ∈ S, Separated X p)
    (hi : ∀ a ∈ X, ∀ b ∈ X, (∀ p ∈ S, a ≡ b [MOD p^2]) → a = b) :
    X.card ≤ capacity S := by
  induction S using Finset.induction_on generalizing X with
  | empty =>
    simpa [capacity] using (card_le_one (s := X)).mpr
      (fun a ha b hb => hi a ha b hb (by simp))
  | @insert p S hp ih =>
    rw [capacity,prod_insert hp,mul_comm]
    have h₁ : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (mem_insert_of_mem hq)
    refine (card_le_mul_card_image (f := (· % p^2)) X (capacity S) ?_).trans
      (Nat.mul_le_mul_left _ (local_bound (hS p (mem_insert_self ..)).one_lt
        (h p (mem_insert_self ..))))
    intro y _
    apply ih h₁
    · exact fun q hq a ha b hb =>
        h q (mem_insert_of_mem hq) a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
    intro a ha b hb he
    apply hi a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    exact he q hq

theorem common_mod (hS : ∀ p ∈ S, Nat.Prime p) {a b : ℕ}
    (h : ∀ p ∈ S, a ≡ b [MOD p^2]) : a ≡ b [MOD period S] := by
  unfold period
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert p S hp ih =>
    have hc : p.Coprime (∏ q ∈ S, q^2) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      exact ((Nat.coprime_primes (hS p (mem_insert_self ..)) (hS q (mem_insert_of_mem hq))).mpr
        (by rintro rfl; contradiction)).pow_right _
    rw [prod_insert hp,← Nat.modEq_and_modEq_iff_modEq_mul (hc.pow_left _)]
    exact ⟨h p (mem_insert_self ..),ih (fun q hq => hS q (mem_insert_of_mem hq))
      (fun q hq => h q (mem_insert_of_mem hq))⟩

/-- Shift the interval of counting without assuming that the
predicate itself has a period. -/
theorem block_bound (hS : ∀ p ∈ S, Nat.Prime p) (hd : 0 < d)
    (hc : ∀ p ∈ S, d.Coprime p) {P : ℕ → Prop}
    (h : ∀ n, P n → ∀ m, P m → n ≡ m [MOD d] →
      ∀ p ∈ S, p ∣ n → ¬p^2 ∣ n → ¬m ≡ 1 [MOD p]) (x : ℕ) :
    ∑ i ∈ range (d * period S), bit (P (i + x)) ≤ (capacity S:ℝ) * d := by
  classical
  let X := (range (d * period S)).filter fun i => P (i+x)
  have he : ∑ i ∈ range (d * period S), bit (P (i+x)) = (X.card:ℝ) := by
    have ht (i : ℕ) : bit (P (i+x)) = if P (i+x) then 1 else 0 := by
      by_cases hp : P (i+x) <;> simp [hp]
    simp_rw [ht]
    rw [← sum_filter,sum_const]
    simp [X]
  rw [he]
  suffices X.card ≤ capacity S * d by exact_mod_cast this
  conv_rhs => arg 2; rw [← card_range d]
  refine card_le_mul_card_image_of_maps_to (s := X) (t := range d) (f := (· % d))
    (fun a _ => mem_range.mpr (Nat.mod_lt _ hd)) _ ?_
  intro y hy'
  let Y := X.filter (fun a => a%d = y)
  let Z := Y.image (· + x)
  have hy (a) (ha : a ∈ Y) : a + x ≡ y + x [MOD d] :=
    Nat.ModEq.add_right x (show a ≡ y [MOD d] from
      (mem_filter.mp ha).2.trans (Nat.mod_eq_of_lt (mem_range.mp hy')).symm)
  suffices Z.card ≤ capacity S by
    rwa [show Z.card = Y.card from card_image_of_injective _ (add_left_injective x)] at this
  apply separated_bound hS
  · intro p hp a ha0 b hb0
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ha0
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hb0
    exact h _ (mem_filter.mp (mem_filter.mp ha).1).2 _ (mem_filter.mp (mem_filter.mp hb).1).2
      ((hy _ ha).trans (hy _ hb).symm) p hp
  intro a ha0 b hb0 he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ha0
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hb0
  have hc' : d.Coprime (period S) :=
    Nat.coprime_prod_right_iff.mpr fun p hp => (hc p hp).pow_right _
  have hr := (Nat.modEq_and_modEq_iff_modEq_mul hc').mp
    ⟨(hy _ ha).trans (hy _ hb).symm,common_mod hS he⟩
  have hlt (a) (ha : a ∈ Y) : a < d * period S :=
    mem_range.mp (mem_filter.mp (mem_filter.mp ha).1).1
  exact congrArg (· + x) ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl x) hr).eq_of_lt_of_lt
    (hlt _ ha) (hlt _ hb))

end NumberTheory.ResiduePatterns
