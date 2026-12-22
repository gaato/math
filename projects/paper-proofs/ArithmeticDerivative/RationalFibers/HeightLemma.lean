module

public import ArithmeticDerivative.RationalFibers.UnitCutoff
public import Mathlib.NumberTheory.PrimeCounting

/-! # The height lemma for the second group of rational fibers -/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.RationalFibers.RunnerUp
open Finset NumberTheory.RationalHeight
open scoped Classical

variable {p N : ℕ} {y : ℚ}

/-- The bijection is on the full fibers, before imposing a height cutoff. -/
theorem scale_bijOn (hp : p.Prime) (ho : 2 < p) :
    Set.BijOn (fun y : ℚ => target p * y) {y | Dq y = 1} {x | Dq x = target p} := by
  have ht := (target_data hp ho).2.2.1
  refine ⟨fun _ hy => (scale_iff hp ho).mpr hy, fun _ _ _ _ h => mul_left_cancel₀ ht h, ?_⟩
  intro x hx
  have he : target p * (x / target p) = x := mul_div_cancel₀ _ ht
  exact ⟨x / target p, (scale_iff hp ho).mp (by rw [he]; exact hx), he⟩

theorem no_odd_square (hy : Dq y = 1) {m : ℕ} (hm : 1 < m) (ho : Odd m) :
    ¬ m^2 ∣ A y := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hm.ne'
  have hq' : 2 < q := by
    have h := hq.two_le
    obtain ⟨a,ha⟩ := ho
    obtain ⟨b,hb⟩ := hd
    by_contra! he
    rw [show q = 2 by omega] at hb
    omega
  exact fun h => odd_square hy hq hq' ((pow_dvd_pow_of_dvd hd 2).trans h)

theorem gcd_cases (hp : p.Prime) (ho : 2 < p) (hy : Dq y = 1) :
    (A y).gcd (p^p) ∈ ({1,p} : Set ℕ) := by
  by_cases hd : p ∣ A y
  · right
    exact Nat.eq_of_mul_eq_mul_left ((target p*y).den_pos.trans_le (le_max_right _ _))
      ((height_product y hp.pos).trans (height_cancelled hy hp ho hd).symm)
  left
  exact (hp.coprime_pow_of_not_dvd hd : (A y).Coprime (p^p)).gcd_eq_one

theorem scaled_height (hp : p.Prime) :
    height (target p*y) = max (A y) (B y * p^p) / (A y).gcd (p^p) := by
  rw [← height_product y hp.pos, Nat.mul_div_cancel _ (Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos _))]

/-- In the target fiber the original input is recovered by dividing by the target.
A rational input is integral exactly when its reduced denominator is one. -/
theorem integral_part (hp : p.Prime) (ho : 2 < p) (hn : p^p ≤ N) :
    ((fiber (target p) N).filter fun x => (x / target p).den = 1) = main (target p) N := by
  have ht := (target_data hp ho).2.2.1
  ext x
  rw [mem_filter]
  by_cases hx : x ∈ fiber (target p) N
  · have he : target p * (x / target p) = x := mul_div_cancel₀ _ ht
    have hy := (scale_iff (y := x / target p) hp ho).mp (by rw [he]; exact (mem_fiber.mp hx).2)
    have h := extra_iff (y := x / target p) hp ho hn
    rw [he,mem_sdiff] at h
    have hh := (mem_fiber.mp hx).1
    simp only [hx, true_and, exceptions, Set.mem_ofPred_eq, hy, hh, and_true] at h ⊢
    rw [← not_iff_not, h]
    have hd := (x / target p).den_pos
    omega
  exact iff_of_false (fun h => hx h.1) (fun h => hx (main_subset _ _ h))

theorem integral_count (hp : p.Prime) (ho : 2 < p) (hn : p^p ≤ N) :
    ((fiber (target p) N).filter fun x => (x / target p).den = 1).card =
      Nat.primeCounting (N / 4) := by
  obtain ⟨ha,hb,ht⟩ := target_data hp ho
  rw [integral_part hp ho hn, main_card, ite_eq_left ⟨ht,hb ▸ hn⟩,ha,
    ← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext q
  rw [mem_primes (by decide : 0 < 4), Nat.mem_primesLE, Nat.le_div_iff_mul_le (by decide),
    mul_comm q, and_comm]

/-- Lemma 4.2 of the rational fibers paper, including the exact prime count. -/
theorem height_lemma (hp : p.Prime) (ho : 2 < p) :
    Set.BijOn (fun y : ℚ => target p * y) {y | Dq y = 1} {x | Dq x = target p} ∧
    (∀ y : ℚ, Dq y = 1 →
      (∀ m : ℕ, 1 < m → Odd m → ¬ m^2 ∣ A y) ∧
      height (target p*y) = max (A y) (B y * p^p) / (A y).gcd (p^p) ∧
      (A y).gcd (p^p) ∈ ({1,p} : Set ℕ)) ∧
    ∀ N : ℕ, p^p ≤ N →
      ((fiber (target p) N).filter fun x => (x / target p).den = 1).card =
        Nat.primeCounting (N / 4) :=
  ⟨scale_bijOn hp ho,
    fun _ hy => ⟨fun _ hm h => no_odd_square hy hm h, scaled_height hp, gcd_cases hp ho hy⟩,
    fun _ hn => integral_count hp ho hn⟩

end ArithmeticDerivative.RationalFibers.RunnerUp
