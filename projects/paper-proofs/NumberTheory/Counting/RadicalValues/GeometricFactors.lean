module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two factors of qʲ−1 and of qʲ+1 for odd j
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset
open scoped Classical

variable {j q r a b t x y : ℕ} {s : Bool}

/-- A single calculation for both signs, using z = q or z = -q. -/
private theorem geometric (z : ℤ) (hj : 0 < j) :
    ∃ u : ℕ, (z-1).natAbs * u = (z^j-1).natAbs ∧ (z-1).natAbs.gcd u ≤ j := by
  let v := ∑ i ∈ range j, z^i
  refine ⟨v.natAbs,by rw [← Int.natAbs_mul,mul_geom_sum],?_⟩
  let d := (z-1).natAbs.gcd v.natAbs
  have hd : (d:ℤ) ∣ z-1 :=
    Int.natAbs_dvd_natAbs.mp (by simpa using (Nat.gcd_dvd_left (z-1).natAbs v.natAbs))
  have hv : (d:ℤ) ∣ v :=
    Int.natAbs_dvd_natAbs.mp (by simpa using (Nat.gcd_dvd_right (z-1).natAbs v.natAbs))
  have hs : (d:ℤ) ∣ v-j := by
    simpa [v,sum_sub_distrib] using
      (dvd_sum (s := range j) (f := fun i => z^i-1) fun i _ =>
        hd.trans (sub_one_dvd_pow_sub_one z i))
  have hu : (d:ℤ) ∣ j := by simpa using dvd_sub hv hs
  exact Nat.le_of_dvd hj (by exact_mod_cast hu)

def Orientation (s : Bool) (j q a x : ℕ) : Prop :=
  if s then q+1 = a ∧ q^j+1 = x else a+1 = q ∧ x+1 = q^j

theorem positive_factor (hj : 2 ≤ j) (ho : Odd j) (he : q^j+1 = x) :
    ∃ a t : ℕ, Orientation true j q a x ∧ a*t = x ∧ a.gcd t ≤ j := by
  obtain ⟨t,h,hg⟩ := geometric (j := j) (-(q:ℤ)) (by omega)
  have ha : (-(q:ℤ)-1).natAbs = q+1 := by omega
  have hb : ((-(q:ℤ))^j-1).natAbs = x := by rw [ho.neg_pow,← Nat.cast_pow]; omega
  rw [ha,hb] at h
  rw [ha] at hg
  exact ⟨_,t,⟨rfl,he⟩,h,hg⟩

theorem negative_factor (hj : 2 ≤ j) (hq : 1 < q) (he : x+1 = q^j) :
    ∃ a t : ℕ, Orientation false j q a x ∧ a*t = x ∧ a.gcd t ≤ j := by
  obtain ⟨t,h,hg⟩ := geometric (j := j) (q:ℤ) (by omega)
  have ha : ((q:ℤ)-1).natAbs = q-1 := by omega
  have hb : ((q:ℤ)^j-1).natAbs = x := by rw [← Nat.cast_pow]; omega
  rw [ha,hb] at h
  rw [ha] at hg
  exact ⟨_,t,⟨by omega,he⟩,h,hg⟩

theorem Orientation.first (h : Orientation s j q a x) (g : Orientation s j r a y) :
    q = r := by
  cases s <;> simp [Orientation] at h g <;> omega

theorem Orientation.value (h : Orientation s j q a x) (g : Orientation s j q b y) :
    x = y := by
  cases s <;> simp [Orientation] at h g <;> omega

private theorem lt_twice (hj : 2 ≤ j) (hq : 1 < q)
    (h : Orientation s j q a x) (ht : a*t = x) :
    t < 2*q^(j-1) := by
  have hp : 0 < q^(j-1) := pow_pos (by omega) _
  have he : q^j = q * q^(j-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  by_contra! hl
  have hh := Nat.mul_le_mul_left a hl
  cases s <;> simp [Orientation] at h
  · nlinarith only [hh,ht,h.2,he,congrArg (· * q^(j-1)) h.1,
      Nat.mul_le_mul_right (q^(j-1)) (show 2 ≤ q from hq)]
  nlinarith only [hh,ht,h.2,he,congrArg (· * q^(j-1)) h.1,hp,Nat.zero_le (q*q^(j-1))]

private theorem impossible (hj : 2 ≤ j) (hq : 1 < q) (hlt : q < r)
    (h : Orientation s j q a x) (g : Orientation s j r b y)
    (ht : a*t = x) (ht' : b*t = y) : False := by
  have h₁ : r+a = q+b := by cases s <;> simp [Orientation] at h g <;> omega
  have h₂ : r^j+x = q^j+y := by cases s <;> simp [Orientation] at h g <;> omega
  have hu := Nat.mul_lt_mul_of_pos_left (lt_twice hj hq h ht)
    (show 0 < r-q by omega)
  have htq : (r-q)*t+q^j = r^j := by
    rw [Nat.sub_mul]
    have hab : r*t + a*t = q*t + b*t := by
      simpa [add_mul] using congrArg (· * t) h₁
    have := Nat.mul_le_mul_right t hlt.le
    omega
  have hp := Nat.mul_le_mul_left (r^2) (Nat.pow_le_pow_left hlt.le (j-2))
  have hs : 2*q^(j-1) * (r-q) + q^j ≤ r^j := by
    rw [show j-1 = 1+(j-2) by omega,pow_add,pow_one,show q^j = q^2*q^(j-2) by
      rw [← pow_add,Nat.add_sub_of_le hj],show r^j = r^2*r^(j-2) by
      rw [← pow_add,Nat.add_sub_of_le hj]]
    have he := Nat.mul_le_mul_right (q^(j-2)) (show 2*q*(r-q)+q^2 ≤ r^2 by
      nlinarith only [congrArg (fun z => z^2) (Nat.sub_add_cancel hlt.le),
        Nat.zero_le ((r-q)^2)])
    nlinarith only [hp,he]
  rw [mul_comm (2*q^(j-1))] at hs
  omega

theorem Orientation.second (hj : 2 ≤ j) (hq : 1 < q) (hr : 1 < r)
    (h : Orientation s j q a x) (g : Orientation s j r b y)
    (ht : a*t = x) (ht' : b*t = y) : q = r :=
  le_antisymm (not_lt.mp fun hlt => impossible hj hr hlt g h ht' ht)
    (not_lt.mp fun hlt => impossible hj hq hlt h g ht ht')

end NumberTheory.Counting.RadicalValues
