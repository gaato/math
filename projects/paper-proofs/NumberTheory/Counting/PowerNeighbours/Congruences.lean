module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting invertible square roots in one period
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.PowerNeighbours
open Finset
open scoped Classical

variable {m u v w : ℕ}

/-- On writing the difference of two squares as (u+v)(u-v), the part
of m left after the first factor must divide the second. -/
private theorem remaining (hm : 0 < m) (hu : m ∣ u * v) :
    m / m.gcd u ∣ v := by
  have hp := Nat.gcd_pos_of_pos_left u hm
  apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_left hp.ne').mp
  rwa [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]

private theorem same_factor (hm : 0 < m) (hv : u ≤ v) (hw : v ≤ w)
    (hc : m.Coprime u) (hv' : m ∣ v^2 - u^2) (hw' : m ∣ w^2 - u^2)
    (he : m.gcd (w+u) = m.gcd (v+u)) : m ∣ 2 * (w-v) := by
  let d := m.gcd (w+u)
  have h₁ : d ∣ w-v := by
    have h : d ∣ v+u := by
      unfold d
      rw [he]
      exact Nat.gcd_dvd_right ..
    simpa [show w+u-(v+u) = w-v by omega] using Nat.dvd_sub (Nat.gcd_dvd_right m (w+u)) h
  have rem (z : ℕ) (hz : u ≤ z) (hs : m ∣ z^2 - u^2) : m / m.gcd (z+u) ∣ z-u := by
    have eq : (z+u)*(z-u) = z^2-u^2 := by
      apply Nat.eq_sub_of_add_eq
      have h := congrArg (fun t => (z+u)*t) (Nat.sub_add_cancel hz)
      nlinarith only [h]
    exact remaining hm (by rwa [eq])
  have hr : m / d ∣ w-u := rem w (hv.trans hw) hw'
  have h₂ : m / d ∣ w-v := by
    have hs : m / d ∣ v-u := by
      unfold d
      rw [he]
      exact rem v hv hv'
    simpa [show w-u-(v-u) = w-v by omega] using Nat.dvd_sub hr hs
  have hp : m ∣ (w+u)*(w-v) := by
    have h := mul_dvd_mul (Nat.gcd_dvd_right m (w+u)) h₂
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)] at h
  have hn : m ∣ (w-u)*(w-v) := by
    have h' := mul_dvd_mul hr h₁
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left ..)] at h'
  apply hc.dvd_of_dvd_mul_left
  rw [← mul_assoc,mul_comm u 2,← show w+u-(w-u) = 2*u by omega,Nat.sub_mul]
  exact Nat.dvd_sub hp hn

/-- Use one root u as reference and encode a root w by gcd(m,w+u)
and the half-period containing w. -/
theorem roots_interval {S : Finset ℕ} {X : ℕ} (hm : 0 < m)
    (hlim : ∀ w ∈ S, 0 < w ∧ w ≤ X ∧ m.Coprime w)
    (hres : ∀ u ∈ S, ∀ w ∈ S, m ∣ w^2 - u^2) :
    S.card ≤ m.divisors.card * ((2*X-1)/m + 1) := by
  obtain hs|hs := S.eq_empty_or_nonempty
  · simp [hs]
  let u := S.min' hs
  have hu : u ∈ S := S.min'_mem _
  let key (v : ℕ) := (m.gcd (v+u), (2*v-1)/m)
  have hstrict (v w : ℕ) (hv : v ∈ S) (hw : w ∈ S) (hvw : v < w) : key v ≠ key w := by
    intro he
    have h := same_factor hm (S.min'_le v hv) hvw.le (hlim u hu).2.2
      (hres u hu v hv) (hres u hu w hw) (congrArg Prod.fst he.symm)
    have hl : m ≤ 2*(w-v) := Nat.le_of_dvd (by omega) h
    have hh : (2*v-1)/m = (2*w-1)/m := congrArg Prod.snd he
    have hp := (hlim v hv).1
    have hdiv := Nat.mod_add_div (2*w-1) m
    rw [← hh] at hdiv
    have := Nat.mul_div_le (2*v-1) m
    have := Nat.mod_lt (2*w-1) hm
    omega
  rw [← card_range ((2*X-1)/m + 1),← card_product]
  refine card_le_card_of_injOn key (fun v hv => mem_product.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hm.ne'⟩,mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (by have := (hlim v hv).2.1; omega)))⟩) ?_
  intro v hv w hw he
  exact le_antisymm (not_lt.mp fun h => hstrict w v hw hv h he.symm)
    (not_lt.mp fun h => hstrict v w hv hw h he)


/-- At most twice the divisor count for roots of a unit in one period. -/
theorem roots_bound {S : Finset ℕ} (hm : 0 < m)
    (hlim : ∀ w ∈ S, 0 < w ∧ w ≤ m ∧ m.Coprime w)
    (hres : ∀ u ∈ S, ∀ w ∈ S, m ∣ w^2 - u^2) :
    S.card ≤ m.divisors.card * 2 := by
  apply (roots_interval hm hlim hres).trans
  have h : (2*m-1)/m < 2 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  exact Nat.mul_le_mul_left _ h

end NumberTheory.Counting.PowerNeighbours
