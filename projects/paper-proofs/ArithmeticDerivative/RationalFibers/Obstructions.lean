module

public import ArithmeticDerivative.RationalFibers.HeightJumps
public import ArithmeticDerivative.Conjectures.UnitPreimages.Denominator
import Mathlib.Tactic.Primality

/-!
# Two lower bounds for a uniform tie cutoff

Israel's two examples give obstructions to a small cutoff. The smaller prime
has a short Lucas certificate. The 1309-digit primality claim stays explicit.
-/

public section
namespace ArithmeticDerivative.RationalFibers.RunnerUp
open UnitPreimages NumberTheory.RationalHeight

variable {L : ℕ}

/-- For a unit preimage with odd denominator, scaling by four keeps that denominator. -/
theorem Ties.lower_of_solution {n d k : ℕ} (h : Ties L) (w : Solution n d k)
    (hc : Nat.Coprime 4 d) : d ≤ L := by
  have he := reduced_den (Nat.zero_lt_of_lt w.hd) (hc.mul_left w.coprime)
  push_cast at he
  rw [mul_div_assoc] at he
  exact he.ge.trans (h.den_bound w.rational.2.1)

theorem Ties.lower_of_primes {p u q : ℕ} (h : Ties L) (hp : p.Prime) (ho : 2 < p)
    (hu : 0 < u) (hc : p.Coprime u) (hd : D u = u+1) (hq : q.Prime)
    (he : p^p = q+u) : p^p ≤ L := by
  have h₂ := (Nat.coprime_primes Nat.prime_two hp).mpr ho.ne
  exact h.lower_of_solution (of_derivative_succ hp hu hc hd hq he) (h₂.pow 2 p)

theorem israel_prime_31 : Nat.Prime (31^31 - 66198) := by
  change Nat.Prime 17069174130723235958610643029059314756044668233
  primality (cert := .search { factors := [645445062887, 3108673501357] })

theorem Ties.lower_31 (h : Ties L) : 31^31 ≤ L :=
  h.lower_of_primes (by primality : Nat.Prime 31) (by decide) (by decide : 0 < 66198)
    (by decide +kernel) (by decide +kernel) israel_prime_31 (by decide +kernel)

theorem Ties.lower_487 (h : Ties L) (hq : Nat.Prime (487^487 - 30)) : 487^487 ≤ L :=
  h.lower_of_primes (by primality : Nat.Prime 487) (by decide) (by decide : 0 < 30)
    (by decide) (by decide +kernel) hq (by decide +kernel)

end ArithmeticDerivative.RationalFibers.RunnerUp
