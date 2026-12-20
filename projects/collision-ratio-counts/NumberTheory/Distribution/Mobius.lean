module

public import NumberTheory.Distribution.Means
public import Mathlib.NumberTheory.ArithmeticFunction.Totient

/-!
# Two divisor sums for the local distribution theorem

Möbius inversion detects the permitted cofactors. Its main term is
the same divisor sum evaluated on uniform residue classes.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution
open ArithmeticFunction Finset Filter Topology

def mu (n : ℕ) : ℝ := moebius n

theorem sum_mu {m : ℕ} (hm : 0 < m) :
    ∑ d ∈ m.divisors, mu d = bit (m = 1) := by
  have he := congrArg (fun f : ArithmeticFunction ℝ => f m) coe_moebius_mul_coe_zeta
  simp only [ArithmeticFunction.mul_apply,ArithmeticFunction.intCoe_apply,ArithmeticFunction.natCoe_apply,ArithmeticFunction.one_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => (moebius x:ℝ) * zeta y)] at he
  refine Eq.trans ?_ (he.trans (by by_cases h : m = 1 <;> simp [h]))
  refine sum_congr rfl fun d hd => ?_
  have hp := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
  simp [mu,zeta_apply,hp.ne']

theorem sum_mu_dvd {m : ℕ} (hm : 0 < m) (x : ℕ) :
    ∑ d ∈ m.divisors, mu d * bit (d ∣ x) = bit (m.Coprime x) := by
  have hg := Nat.gcd_pos_of_pos_left x hm
  have hs : m.divisors.filter (· ∣ x) = (m.gcd x).divisors := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff,hm.ne',hg.ne']
  have he (d : ℕ) : mu d * bit (d ∣ x) = if d ∣ x then mu d else 0 := by
    by_cases h : d ∣ x <;> simp [h]
  simp only [he, ← sum_filter, hs, sum_mu hg]

theorem sum_mu_div {m : ℕ} (hm : 0 < m) (a : ℝ) :
    ∑ d ∈ m.divisors, mu d * (a / d) = m.totient * (a / m) := by
  have he := congrArg (fun f : ArithmeticFunction ℝ => f m) (coe_moebius_mul_coe_id ℝ)
  simp only [ArithmeticFunction.mul_apply,ArithmeticFunction.intCoe_apply,ArithmeticFunction.natCoe_apply,ArithmeticFunction.id_apply,totient_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => (moebius x:ℝ) * y)] at he
  rw [← he,sum_mul]
  refine sum_congr rfl fun d hd => ?_
  have hd' := Nat.pos_of_mem_divisors hd
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity),mu]
  field_simp

theorem mu_lt_totient {m : ℕ} (hm : 1 < m) : mu m < (m.totient:ℝ) := by
  by_cases h : m = 2
  · subst m
    simp [mu,moebius_apply_prime Nat.prime_two,Nat.totient_two]
  have hh : 1 < m.totient := by
    have h₁ := Nat.totient_pos.mpr (show 0 < m by omega)
    have h₂ : m.totient ≠ 1 := mt Nat.totient_eq_one_iff.mp (by omega)
    omega
  exact lt_of_le_of_lt (by unfold mu; exact_mod_cast
    ((le_abs_self _).trans (abs_moebius_le_one (n := m))) : mu m ≤ 1) (by exact_mod_cast hh)

end NumberTheory.Distribution
