module

public import NumberTheory.Distribution.PrimeArcs.Weights
public import NumberTheory.Counting.Sieve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating the primes that control a short arc

Primes below a fixed cutoff and those from Y up to Y³ may be
averaged without the arc constraint. The two-residue sieve bounds
the cost of dropping both sets of constraints by a constant.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs

open Finset Filter Real Topology
variable {p q N P Q Y n : ℕ} {s t : Finset ℕ} {x y δ C : ℝ}

open NumberTheory.Counting

variable {d R : ℕ}

def odds (Y : ℕ) := (Nat.primesBelow Y).erase 2
def product (s : Finset ℕ) := ∏ p ∈ s, (1-2/(p:ℝ))

theorem odds_iff : p ∈ odds Y ↔ Nat.Prime p ∧ 3 ≤ p ∧ p < Y := by
  rw [odds,mem_erase,Nat.mem_primesBelow]
  constructor
  · rintro ⟨h,hy,hp⟩
    have := hp.two_le
    exact ⟨hp,by omega,hy⟩
  rintro ⟨hp,h,hy⟩
  exact ⟨by omega,hy,hp⟩

theorem odds_mono : Monotone odds := fun _ _ h => erase_subset_erase _ (Nat.primesBelow_mono h)

theorem product_pos (hs : ∀ p ∈ s, 3 ≤ p) : 0 < product s :=
  prod_pos fun _ hp => fraction_pos (hs _ hp)

theorem odds_pos (Y : ℕ) : 0 < product (odds Y) :=
  product_pos fun _ hp => (odds_iff.mp hp).2.1

theorem product_sdiff (ht : t ⊆ s) : product (s \ t)*product t = product s :=
  prod_sdiff ht

private theorem expense (h₃ : 3 ≤ p) (hd : p.Coprime d) (N : ℕ) :
    avg (p^N) (weight d N p) * (1-2/(p:ℝ))^6 ≤ 1 := by
  have hf := fraction_pos h₃
  have hl : 1+12/(p:ℝ) ≤ (1+2/(p:ℝ))^6 := by
    have hn : (0:ℝ) ≤ 2/p := by positivity
    have hb := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ 2/p) 6
    norm_num at hb
    exact le_trans (le_of_eq (by ring)) hb
  apply (mul_le_mul_of_nonneg_right ((weight_average h₃ hd N).trans hl) (by positivity)).trans
  rw [←mul_pow]
  exact pow_le_one₀ (by positivity) (by nlinarith only [sq_nonneg (2/(p:ℝ))])

theorem outside_bound (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p ∧ p.Coprime d) (N : ℕ) :
    avg (period N s) (tilt (weight d N) s) * (product s)^6 ≤ 1 := by
  rw [avg_product (fun p hp => (hs p hp).1) (weight_mod d N),product,
    ←prod_pow,←prod_mul_distrib]
  refine prod_le_one₀ ?_ (fun p hp => expense (hs p hp).2.1 (hs p hp).2.2 N)
  intro p _
  exact mul_nonneg (div_nonneg (sum_nonneg fun _ _ => (weight_pos ..).le) (by positivity))
    (by positivity)

private theorem cube_sieve (hy : 2 < Y) (hl : 1 ≤ log Y) :
    1 ≤ 4056 * (log Y)^2 * product (odds (Y^3)) := by
  have hh := pair_product_lower (Y := Y^3) ((by omega : 1 < Y).trans_le (Nat.le_self_pow (by decide) Y))
  rw [Nat.cast_pow,log_pow] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (odds_pos _).le
  norm_num
  nlinarith only [hl,sq_nonneg (log Y-1),show 1 ≤ (log Y)^2 by nlinarith]

theorem split_products (hq : Q ≤ Y) (hy : 2 < Y) (hl : 1 ≤ log Y) :
    let a := odds Y \ odds Q
    let b := odds (Y^3) \ a
    (log Y)^2 * product a ≤ 4 / product (odds Q) ∧
    1 ≤ (16224 / product (odds Q)) * product b := by
  intro a b
  have ha : a ⊆ odds Y := sdiff_subset
  have ht : a ⊆ odds (Y^3) := ha.trans (odds_mono (Nat.le_self_pow (by decide) Y))
  have hb : 0 < product b :=
    product_pos fun _ hp => (odds_iff.mp (mem_sdiff.mp hp).1).2.1
  have hu : (log Y)^2 * product a ≤ 4 / product (odds Q) := by
    rw [le_div_iff₀ (odds_pos Q),mul_assoc,product_sdiff (odds_mono hq)]
    exact pair_product_upper hy
  refine ⟨hu,?_⟩
  have he : product b * product a = product (odds (Y^3)) := product_sdiff ht
  have hh := cube_sieve hy hl
  rw [←he] at hh
  have hi := mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ 4056*product b by positivity)
  simp only [div_eq_mul_inv] at hi ⊢
  linarith only [hh,hi]

end NumberTheory.Distribution.PrimeArcs
