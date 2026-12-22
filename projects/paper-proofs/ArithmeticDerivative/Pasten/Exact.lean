module

public import ArithmeticDerivative.Pasten.Reduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact energies next to an odd prime power
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Pasten
open Finset Generalized UniqueFactorizationMonoid
open scoped Classical

variable {a b x y q j B : ℕ}

theorem Neighbours.even (h : Neighbours x q j) : 2 ∈ x.primeFactors := by
  have hn := h.one_lt
  have hq := h.2.1
  obtain ⟨k,hk⟩ := (h.1.odd_of_ne_two (by omega)).pow (n := j)
  have he := h.2.2.2
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by omega,by omega⟩

private theorem one_small (t : Layout a b x y 1) {f : ℕ → ℤ}
    (hf : ∀ p, (f p).natAbs ≤ B) (he : deriv f x = deriv f y)
    (hne : deriv f y ≠ 0) : Small a b B := by
  have hn := t.neighbours
  have hd (n : ℕ) (h : n = x ∨ n = y) : deriv f n = deriv f y := by
    rcases h with rfl|rfl
    · exact he
    rfl
  have hc := hd (a+b) (by omega)
  refine ⟨f,hf,?_⟩
  unfold AdditiveAt W
  rcases hn.2.2 with rfl|rfl
  · rw [hc,hd b (by omega),deriv_one]
    simp [hne]
  rw [hc,hd a (by omega),deriv_one]
  simp [hne]

/-- The first admissible positive digit at q is forced by the content
of the derivative at x. The other digits can be reduced
in descending order by passing multiples to smaller primes. -/
theorem Neighbours.witness_via (h : Neighbours x q j) (t : Layout a b x (q^j) 1)
    (hd : minDigit x (powerCoeff q j) ≤ B)
    (hodd : ReductionSteps x B)
    (heven : powerCoeff q j * minDigit x (powerCoeff q j) + pivot x * oddOrder x ≤
      pivot x * B) : Small a b B := by
  let A := powerCoeff q j
  let d := minDigit x A
  have hv : content x ∣ ((A:ℤ)*d).natAbs :=
    (attainable x _).mp (minDigit_witness h.one_lt A)
  obtain ⟨g,hg,he⟩ := reduced_witness_via h.even hv hodd (by
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]; exact heven)
  let f (p : ℕ) : ℤ := if p = q then d else g p
  have hj : 0 < j := lt_of_lt_of_le (by decide : 0 < 2) h.2.2.1
  have hf : ∀ p, (f p).natAbs ≤ B := by
    intro p
    by_cases hp : p = q
    · simpa only [f,ite_eq_left hp,Int.natAbs_natCast] using hd
    simpa only [f,ite_eq_right hp] using hg p
  have hx : deriv f x = (A:ℤ)*d := by
    refine (deriv_on (dvd_refl x) t.posX (f := g) ?_).trans he
    intro p hp
    have hne : p ≠ q := fun he => excluded hp t.xy (he.symm ▸ dvd_pow_self q hj.ne')
    exact ite_eq_right hne
  have hq : deriv f (q^j) = (A:ℤ)*d := by
    rw [power_deriv f h.1 hj,show f q = d from ite_eq_left rfl]
  have hd' := minDigit_pos h.one_lt A
  have ha' : 0 < A := Nat.mul_pos hj (pow_pos h.1.pos _)
  apply one_small t hf (hx.trans hq.symm)
  rw [hq]
  exact mul_ne_zero (by exact_mod_cast ha'.ne') (by exact_mod_cast hd'.ne')

theorem Neighbours.exact_via (h : Neighbours x q j) (ha : 0 < a) (hb : 0 < b)
    (t : Layout a b x (q^j) 1)
    (hodd : ReductionSteps x (minDigit x (powerCoeff q j)))
    (heven : powerCoeff q j * minDigit x (powerCoeff q j) + pivot x * oddOrder x ≤
      pivot x * minDigit x (powerCoeff q j)) :
    energy a b = ↑(minDigit x (powerCoeff q j)) := by
  have hu := energy_le_iff.mpr (h.witness_via t le_rfl hodd heven)
  refine le_antisymm hu ?_
  obtain ⟨e,he⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hu)
  rw [← he]
  exact WithTop.coe_le_coe.mpr (h.content_lower ha hb t (energy_le_iff.mp he.ge))

theorem Neighbours.witness (h : Neighbours x q j) (t : Layout a b x (q^j) 1)
    (hd : minDigit x (powerCoeff q j) ≤ B)
    (hodd : ∀ p ∈ x.primeFactors.erase 2, x.factorization 2*p/2 ≤ B)
    (heven : powerCoeff q j * minDigit x (powerCoeff q j) + pivot x * oddOrder x ≤
      pivot x * B) : Small a b B :=
  h.witness_via t hd (.at_two h.even hodd) heven

theorem Neighbours.exact (h : Neighbours x q j) (ha : 0 < a) (hb : 0 < b)
    (t : Layout a b x (q^j) 1)
    (hodd : ∀ p ∈ x.primeFactors.erase 2, x.factorization 2*p/2 ≤ minDigit x (powerCoeff q j))
    (heven : powerCoeff q j * minDigit x (powerCoeff q j) + pivot x * oddOrder x ≤
      pivot x * minDigit x (powerCoeff q j)) :
    energy a b = ↑(minDigit x (powerCoeff q j)) :=
  h.exact_via ha hb t (.at_two h.even hodd) heven

end ArithmeticDerivative.Pasten
