module

public import ArithmeticDerivative.Dynamics.Divisibility
import Mathlib.Tactic.Ring

/-!
# Products of prime self-powers

The same criterion governs denominators of rational unit preimages,
gaps in triple collisions, and prime multiples in affine equations.
-/

public section
namespace ArithmeticDerivative.IntegralSlope

variable {n p m c k : ℕ}

theorem self_power (hp : p.Prime) (hd : p ∣ n) (he : n ∣ D n) : p^p ∣ n :=
  (permanent_iff hp).mp fun i => hd.trans (stable_dvd_iterate he i)

theorem remove_power (hp : p.Prime) : p^p*m ∣ D (p^p*m) ↔ m ∣ D m := by
  rw [D_prime_self_mul hp,Nat.mul_dvd_mul_iff_left (pow_pos hp.pos p),
    ← Nat.dvd_add_iff_right (dvd_refl m)]

/-- A positive integer with integral logarithmic derivative k is a product
of exactly k prime self-powers, allowing repetitions. -/
theorem product_iff :
    0 < c ∧ D c = c * k ↔ ∃ ps : List ℕ, ps.length = k ∧
      (∀ p ∈ ps, p.Prime) ∧ c = (ps.map fun p => p ^ p).prod := by
  constructor
  · induction k generalizing c with
    | zero =>
      rintro ⟨hc, hd⟩
      rw [mul_zero, D_eq_zero_iff] at hd
      exact ⟨[], rfl, by simp, by simp; omega⟩
    | succ k ih =>
      rintro ⟨hc, hd⟩
      have hne : c ≠ 1 := by rintro rfl; simp at hd
      obtain ⟨p, hp, hpc⟩ := Nat.exists_prime_and_dvd hne
      obtain ⟨b, rfl⟩ := self_power hp hpc (by rw [hd]; exact dvd_mul_right ..)
      rw [D_prime_self_mul hp, mul_assoc] at hd
      have he := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) hd
      rw [Nat.mul_succ] at he
      obtain ⟨ps, hlen, hps, hb⟩ := ih ⟨Nat.pos_of_mul_pos_left hc, by omega⟩
      exact ⟨p :: ps, by simp [hlen], List.forall_mem_cons.mpr ⟨hp, hps⟩, by simp [hb]⟩
  · rintro ⟨ps, rfl, hps, rfl⟩
    induction ps with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨hp, hps⟩ := List.forall_mem_cons.mp hps
      obtain ⟨hc, hd⟩ := ih hps
      rw [List.map_cons, List.prod_cons, List.length_cons, D_prime_self_mul hp, hd]
      exact ⟨Nat.mul_pos (Nat.pow_pos hp.pos) hc, by ring⟩

end ArithmeticDerivative.IntegralSlope
