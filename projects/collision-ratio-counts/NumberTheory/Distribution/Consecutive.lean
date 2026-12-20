module

public import NumberTheory.Distribution.Counting
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Avoiding primes at two consecutive residues

The period may be any common multiple. Translating by the product
of the primes already treated leaves their tests unchanged, and cycles
through every residue at the next prime.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution

open Finset

variable {b p d : ℕ}

theorem sum_shift_period {f : ℕ → ℝ} (h : ∀ n, f (n+b) = f n) (j : ℕ) :
    ∑ n ∈ range b, f (n+j) = ∑ n ∈ range b, f n := by
  have hi := sum_range_add f j b
  have he := sum_range_add f b j
  rw [Nat.add_comm j b] at hi
  have h₁ (n : ℕ) : f (b+n) = f n := (congrArg f (Nat.add_comm b n)).trans (h n)
  have h₂ (n : ℕ) : f (j+n) = f (n+j) := congrArg f (Nat.add_comm j n)
  simp only [h₁] at he
  simp only [h₂] at hi
  linarith only [hi,he]

theorem sum_divisible_step (hp : 0 < p) (hd : p.Coprime d) (r : ℕ) :
    ∑ i ∈ range p, bit (p ∣ r+d*i) = 1 := by
  let g := fun i => (r+d*i)%p
  have hi : Set.InjOn g ↑(range p) := by
    intro i hi j hj h
    have he : r+d*i ≡ r+d*j [MOD p] := h
    exact ((he.add_left_cancel' r).cancel_left_of_coprime hd).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have hs : (range p).image g = range p := by
    refine eq_of_subset_of_card_le ?_ (card_image_iff.mpr hi).ge
    intro i ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.mod_lt _ hp)
  have hu : ∑ i ∈ range p, bit (i = 0) = 1 := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hp) (fun i _ hn => bit_no hn),bit_yes rfl]
  rw [← hs,sum_image hi] at hu
  simpa only [g,← Nat.dvd_iff_mod_eq_zero] using hu

theorem sum_step {f g : ℕ → ℝ} {w : ℝ} (hp : 0 < p)
    (hb : ∀ n, f (n+b) = f n) (hd : ∀ r, ∑ i ∈ range p, f (r+d*i) = w * g r) :
    ∑ n ∈ range b, f n = w / p * ∑ r ∈ range b, g r := by
  have he : (p:ℝ) * (∑ n ∈ range b, f n) = w * ∑ r ∈ range b, g r := by
    calc
      _ = ∑ i ∈ range p, ∑ r ∈ range b, f (r+d*i) := by
        simp_rw [sum_shift_period hb]
        rw [sum_const,card_range,nsmul_eq_mul]
      _ = _ := by rw [sum_comm]; simp_rw [hd,← mul_sum]
  field_simp
  linarith only [he]

theorem sum_divisible_period (hp : 0 < p) (hb : p ∣ b) (j : ℕ) :
    ∑ r ∈ range b, bit (p ∣ r+j) = (b:ℝ)/p := by
  have h₁ : ∀ r : ℕ, bit (p ∣ r+b+j) = bit (p ∣ r+j) := by
    intro r
    rw [Nat.add_right_comm, Nat.dvd_add_iff_left hb |>.symm]
  have h₂ : ∀ r : ℕ, (∑ i ∈ range p, bit (p ∣ r+1*i+j)) = 1 * (1:ℝ) := by
    intro r
    simpa only [one_mul,Nat.add_right_comm r _ j] using
      sum_divisible_step hp (Nat.coprime_one_right p) (r+j)
  rw [sum_step (d := 1) (w := 1) (g := fun _ => 1) hp h₁ h₂,sum_const,card_range,
    nsmul_eq_mul]
  ring

def avoidsPair (S : Finset ℕ) (r : ℕ) : Prop :=
  ∀ p ∈ S, ¬p ∣ r ∧ ¬p ∣ r+1

theorem avoidsPair_shift {S : Finset ℕ} (h : ∀ p ∈ S, p ∣ d) (r : ℕ) :
    avoidsPair S (r+d) ↔ avoidsPair S r := by
  unfold avoidsPair
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  rw [Nat.add_right_comm r d 1,← Nat.dvd_add_iff_left (h p hp),← Nat.dvd_add_iff_left (h p hp)]

private theorem avoid_step {S : Finset ℕ} (hp : p.Prime) (hd : p.Coprime d)
    (hs : ∀ q ∈ S, q ∣ d) (r : ℕ) :
    (∑ i ∈ range p, bit (avoidsPair (insert p S) (r+d*i))) =
      ((p:ℝ)-2) * bit (avoidsPair S r) := by
  have he (i : ℕ) : bit (avoidsPair (insert p S) (r+d*i)) =
      (1 - bit (p ∣ r+d*i) - bit (p ∣ r+1+d*i)) * bit (avoidsPair S r) := by
    have hi : avoidsPair (insert p S) (r+d*i) ↔
        ((¬p ∣ r+d*i ∧ ¬p ∣ r+1+d*i) ∧ avoidsPair S r) := by
      rw [← avoidsPair_shift (d := d*i) (fun q hq => dvd_mul_of_dvd_left (hs q hq) _) r]
      simp only [avoidsPair,forall_mem_insert,Nat.add_right_comm r (d*i) 1]
    rw [hi]
    by_cases h : p ∣ r+d*i
    · have hn : ¬p ∣ r+1+d*i := by
        rw [Nat.add_right_comm,Nat.dvd_add_right h]
        exact hp.not_dvd_one
      simp [h,hn]
    by_cases h' : p ∣ r+1+d*i <;> simp [h,h']
  simp_rw [he]
  rw [← sum_mul,sum_sub_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    sum_divisible_step hp.pos hd,sum_divisible_step hp.pos hd]
  ring

/-- Exact fraction of residues where no selected prime divides either
of two consecutive integers. -/
theorem consecutive_avoidance (S : Finset ℕ) (hs : ∀ q ∈ S, Nat.Prime q)
    (hb : ∀ q ∈ S, q ∣ b) :
    (∑ r ∈ range b, bit (avoidsPair S r)) =
      (b:ℝ) * ∏ q ∈ S, (1 - 2 / (q:ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp [avoidsPair]
  | @insert p S hn ih =>
    let d := ∏ q ∈ S, q
    have hp := hs p (mem_insert_self ..)
    have ht (q : ℕ) (hq : q ∈ S) := hs q (mem_insert_of_mem hq)
    have hd : p.Coprime d := Nat.Coprime.prod_right (fun q hq =>
      (Nat.coprime_primes hp (ht q hq)).mpr (by rintro rfl; contradiction))
    have hu (q : ℕ) (hq : q ∈ S) : q ∣ d := dvd_prod_of_mem id hq
    have hf (r : ℕ) : bit (avoidsPair (insert p S) (r+b)) = bit (avoidsPair (insert p S) r) := by
      rw [avoidsPair_shift hb]
    rw [sum_step hp.pos hf (avoid_step hp hd hu),ih ht (fun q hq => hb q (mem_insert_of_mem hq)),
      prod_insert hn]
    have hp' := hp.pos
    field_simp

/-- Prescribing one further residue class multiplies the fraction by
the reciprocal of its modulus, provided all the moduli are coprime. -/
theorem consecutive_with_residue (S : Finset ℕ)
    (hb : ∀ q ∈ S, q ∣ b) (hp : 0 < p) (hpb : p ∣ b)
    (hc : ∀ q ∈ S, p.Coprime q) (j : ℕ) :
    (∑ r ∈ range b, bit (p ∣ r+j ∧ avoidsPair S r)) =
      1/(p:ℝ) * ∑ r ∈ range b, bit (avoidsPair S r) := by
  let d := ∏ q ∈ S, q
  have hd : p.Coprime d := Nat.Coprime.prod_right hc
  have hu (q : ℕ) (hq : q ∈ S) : q ∣ d := dvd_prod_of_mem id hq
  have hv (r : ℕ) : bit (p ∣ r+b+j ∧ avoidsPair S (r+b)) = bit (p ∣ r+j ∧ avoidsPair S r) := by
    rw [Nat.add_right_comm,← Nat.dvd_add_iff_left hpb,avoidsPair_shift hb]
  refine sum_step (d := d) hp hv fun r => ?_
  have he (i : ℕ) : bit (p ∣ r+d*i+j ∧ avoidsPair S (r+d*i)) =
      bit (p ∣ r+j+d*i) * bit (avoidsPair S r) := by
    rw [Nat.add_right_comm r (d*i) j,avoidsPair_shift (fun q hq => dvd_mul_of_dvd_left (hu q hq) i)]
    by_cases h : avoidsPair S r <;> simp [h]
  simp_rw [he]
  rw [← sum_mul,sum_divisible_step hp hd]

end NumberTheory.Distribution
