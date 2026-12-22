module

public import ArithmeticDerivative.Basic
public import NumberTheory.Distribution.PrimeMeans
public import NumberTheory.Congruences
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Reduced residue classes for the logarithmic derivative

On multiplying by a prime, a shifted derivative transforms linearly.
The relevant congruence either has no solutions or is one reduced residue
class. The prime number theorem for progressions is uniform here since
only finitely many residue classes occur for each fixed modulus.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Distribution

open NumberTheory.Distribution
open Finset Filter Topology Real

def shift (t d : ℕ) := D d + t*d

/-- The same reference population, integers coprime to B, is kept while
the modulus varies over divisors of B. -/
def hits (B m t n : ℕ) := bit (B.Coprime n ∧ m ∣ shift t n)
def eligible (B m t d : ℕ) := bit (B.Coprime d ∧ m.Coprime (shift t d))

variable {B m d t : ℕ}

theorem shift_prime (t d : ℕ) {q : ℕ} (hq : q.Prime) :
    shift t (d*q) = d + shift t d * q := by
  rw [shift,D_mul,D_prime hq,shift]; ring

private theorem coprime_of_solution {a x : ℕ} (hd : m.Coprime d)
    (h : m ∣ d + a*x) : m.Coprime a := by
  have hd' : m.gcd a ∣ d := (Nat.dvd_add_left
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right m a) x)).mp (dvd_trans (Nat.gcd_dvd_left m a) h)
  exact (hd.of_dvd_left (Nat.gcd_dvd_left m a)).eq_one_of_dvd hd'

theorem hits_prime (hB : m ∣ B) (t d : ℕ) {q : ℕ} (hq : q.Prime) :
    (B.Coprime (d*q) ∧ m ∣ shift t (d*q)) ↔
      (B.Coprime d ∧ m.Coprime (shift t d)) ∧ B.Coprime q ∧ m ∣ d + shift t d*q := by
  rw [shift_prime t d hq,Nat.coprime_mul_iff_right]
  exact ⟨fun ⟨⟨hd,hc⟩,h⟩ => ⟨⟨hd,coprime_of_solution (hd.of_dvd_left hB) h⟩,hc,h⟩,
    fun ⟨⟨hd,_⟩,hc,h⟩ => ⟨⟨hd,hc⟩,h⟩⟩

theorem class_of_eligible (hm : 0 < m) (hB : m ∣ B)
    (h : B.Coprime d ∧ m.Coprime (shift t d)) :
    ∃ r < m, r.Coprime m ∧ ∀ q : ℕ, q.Prime →
      ((B.Coprime (d*q) ∧ m ∣ shift t (d*q)) ↔ B.Coprime q ∧ q ≡ r [MOD m]) := by
  obtain ⟨r,hr,he⟩ := NumberTheory.linear_residue hm h.2 d
  have hcop : m.Coprime r := by
    apply coprime_of_solution (x := shift t d) (h.1.of_dvd_left hB)
    rw [mul_comm r]
    exact (he r).mpr (Nat.mod_eq_of_lt hr)
  refine ⟨r,hr,hcop.symm,fun q hq => ?_⟩
  rw [hits_prime hB t d hq, and_iff_right h, he, Nat.ModEq, Nat.mod_eq_of_lt hr]

private theorem uniform_classes {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ r < m, r.Coprime m →
      |(∑ q ∈ Ioc 0 ⌊x⌋₊ with q.Prime ∧ q ≡ r [MOD m], log q) / x -
        (m.totient:ℝ)⁻¹| < ε := by
  have : NeZero m := ⟨hm.ne'⟩
  simp only [← mem_range]
  apply (eventually_all_finset _).mpr
  intro r _
  by_cases h : r.Coprime m
  · filter_upwards [Metric.tendsto_nhds.mp
      (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop h) ε hε] with x hx _
    rwa [Real.dist_eq] at hx
  simp [h]

/-- Removing the finitely many prime divisors of B costs at most H B. -/
private theorem remove_primes (hb : 0 < B) (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    |(∑ q ∈ s with B.Coprime q, log q) - ∑ q ∈ s, log q| ≤ H B := by
  have he := sum_filter_add_sum_filter_not s (fun q => B.Coprime q) (fun q => log q)
  rw [← he, ← sub_sub,sub_self,zero_sub,abs_neg,abs_of_nonneg]
  · refine le_trans ?_ (prime_log_bound (n := B) (mem_Ioc.mpr ⟨hb,le_rfl⟩))
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨h,h'⟩ := mem_filter.mp hq
      have hp := hs q h
      exact Nat.mem_primeFactors.mpr ⟨hp,not_not.mp
        (fun he => h' (hp.coprime_iff_not_dvd.mpr he).symm),hb.ne'⟩
    exact fun q hq _ => log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le)
  exact sum_nonneg fun q hq => log_nonneg (by exact_mod_cast (hs q (mem_filter.mp hq).1).one_le)

theorem primeMean_hits (hb : 0 < B) (hB : m ∣ B) (t : ℕ) :
    PrimeMean (hits B m t) (fun d => eligible B m t d / m.totient) := by
  have hm := Nat.pos_of_dvd_of_pos hB hb
  intro ε hε
  have ht : Tendsto (fun x : ℝ => H B / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [uniform_classes hm (half_pos hε),ht.eventually (gt_mem_nhds (half_pos hε)),
    eventually_gt_atTop 0] with x hx ht' hpos d
  by_cases he : B.Coprime d ∧ m.Coprime (shift t d)
  · obtain ⟨r,hr,hc,hq⟩ := class_of_eligible hm hB he
    let s := (Ioc 0 ⌊x⌋₊).filter fun q => q.Prime ∧ q ≡ r [MOD m]
    have eq : primeSum (hits B m t) d x =
        ∑ q ∈ s with B.Coprime q, log q := by
      unfold s
      rw [primeSum,filter_filter,sum_filter,sum_filter]
      refine sum_congr rfl fun q _ => ?_
      by_cases h : q.Prime
      · by_cases h' : q ≡ r [MOD m] <;> by_cases h'' : B.Coprime q <;>
          simp [hits,h,hq q h,h',h'']
        rw [bit_yes h'',ite_eq_left h'',mul_one]
      simp [h]
    rw [eq, eligible,bit_yes he,one_div]
    refine (abs_sub_le _ ((∑ q ∈ s, log q) / x) _).trans_lt ?_
    have hl := remove_primes hb s (fun q h => (mem_filter.mp h).2.1)
    rw [← sub_div, abs_div, abs_of_pos hpos]
    exact (add_lt_add ((div_le_div_of_nonneg_right hl hpos.le).trans_lt ht')
      (hx _ hr hc)).trans_eq (add_halves ε)
  have eq : primeSum (hits B m t) d x = 0 := by
    refine sum_eq_zero fun q hq => ?_
    simp [hits,hits_prime hB t d (mem_filter.mp hq).2,he]
  simpa [eq,eligible,he] using hε

end ArithmeticDerivative.Distribution
