module

public import ArithmeticDerivative.Conjectures.UnitPreimages.Finite
public import ArithmeticDerivative.Conjectures.UnitPreimages.Gap
import Mathlib.Tactic.IntervalCases

/-!
# The first possible numerator size

At most four distinct primes force a numerator 30q and a denominator
p^p = q+30. The two primes on the right suffice as well.
-/

public section
namespace ArithmeticDerivative.UnitPreimages

open NumberTheory

variable {n d k p q u : ℕ}

private theorem prime_large (hp : p.Prime) (h : ¬p ∣ 30) : 5 < p := by
  by_contra! he
  interval_cases p <;> first | exact absurd hp (by decide) | exact h (by decide)

private theorem large_coprime (hp : p.Prime) (h : 5 < p) : p.Coprime 30 := by
  rw [show 30 = 2*(3*5) by decide]
  have aux (q : ℕ) (hq : q.Prime) (hl : q ≤ 5) : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr fun hd => h.not_ge ((Nat.le_of_dvd hq.pos hd).trans hl)
  exact (aux 2 Nat.prime_two (by decide)).mul_right
    ((aux 3 Nat.prime_three (by decide)).mul_right (aux 5 (by decide) le_rfl))

private theorem at_most_one (hu : u ≠ 0) (h : u.primeFactorsList.length ≤ 1) :
    u = 1 ∨ u.Prime := by
  by_cases he : u = 1
  · exact Or.inl he
  have h0 : u.primeFactorsList.length ≠ 0 := by
    rw [Ne, List.length_eq_zero_iff, Nat.primeFactorsList_eq_nil]
    exact not_or.mpr ⟨hu,he⟩
  obtain ⟨r,hr⟩ := List.length_eq_one_iff.mp (show u.primeFactorsList.length = 1 by omega)
  have hn := Nat.prod_primeFactorsList hu
  rw [hr, List.prod_singleton] at hn
  exact Or.inr (hn ▸ Nat.prime_of_mem_primeFactorsList (n := u) (p := r) (by simp [hr]))

/-- If u = rs with r,s ≥ 7, the estimate is (r-6)(s-6) ≥ 0. -/
private theorem six_bound (hu : u ≠ 0) (hc : u.Coprime 30)
    (h : u.primeFactorsList.length ≤ 2) : 6*D u ≤ u+36 := by
  by_cases hl : u.primeFactorsList.length ≤ 1
  · rcases at_most_one hu hl with he | hp
    · simp [he]
    · rw [D_prime hp]; omega
  obtain ⟨r,s,he⟩ := List.length_eq_two.mp (show u.primeFactorsList.length = 2 by omega)
  have hn := Nat.prod_primeFactorsList hu
  rw [he, List.prod_cons, List.prod_singleton] at hn
  have aux (r : ℕ) (hr : r ∈ u.primeFactorsList) : r.Prime ∧ 6 ≤ r := by
    have hp := Nat.prime_of_mem_primeFactorsList hr
    exact ⟨hp,prime_large hp (hp.coprime_iff_not_dvd.mp
      (hc.of_dvd_left (Nat.dvd_of_mem_primeFactorsList hr)))⟩
  obtain ⟨hr,hr'⟩ := aux r (by simp [he])
  obtain ⟨hs,hs'⟩ := aux s (by simp [he])
  rw [← hn, D_prime_mul hr, D_prime hs]
  nlinarith

namespace Solution
variable (w : Solution n d k)
include w

private theorem six_dvd (hc : n.primeFactors.card ≤ 4) : 6 ∣ n := by
  have hk := w.one_of_lt_sixty (by omega)
  have hl := w.slope_lt
  rw [hk, Nat.cast_one] at hl
  have aux (p : ℕ) (hp : p.Prime) (hle : p ≤ 3) : p ∣ n := by
    by_contra hn
    have hm : p ∉ n.primeFactors := fun h => hn (Nat.dvd_of_mem_primeFactors h)
    have h₀ : (0:ℚ) < p := by exact_mod_cast hp.pos
    have he : (1:ℚ)/3 ≤ 1/p :=
      div_le_div_of_nonneg_left zero_le_one h₀ (by exact_mod_cast hle)
    have hq : (primesBelow 12).card = 5 ∧ S (primesBelow 12) < 4/3 := by decide +kernel
    have hb := (sum_le_of_missing (primeSet_factors n) hp hm (b := 12) (by decide)
      (by rw [hq.1]; omega)).trans_lt hq.2
    linarith
  exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
    (aux 2 Nat.prime_two (by decide)) (aux 3 Nat.prime_three le_rfl)

private theorem thirty_dvd (hc : n.primeFactors.card ≤ 4) : 30 ∣ n := by
  have hsix := w.six_dvd hc
  have hk := w.one_of_lt_sixty (by omega)
  obtain ⟨p,hp,rfl⟩ := w.self_iff.mp hk
  have hpd : p ∣ p^p := dvd_pow_self _ hp.ne_zero
  have h6 := (w.coprime.of_dvd hsix hpd).symm
  have hp5 : 5 ≤ p := by
    by_contra! h
    interval_cases p <;> first | exact absurd hp (by decide) | exact absurd h6 (by decide)
  have hd : 5^5 ≤ p^p :=
    (Nat.pow_le_pow_left hp5 5).trans (Nat.pow_le_pow_right hp.pos hp5)
  refine (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd hsix ?_
  by_contra h5
  obtain ⟨u,rfl⟩ := hsix
  have hu := (Nat.pos_of_mul_pos_left w.hn).ne'
  have hcop : u.Coprime 30 := (Nat.coprime_of_squarefree_mul w.numerator_squarefree).symm.mul_right
    ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
      (fun h => h5 (dvd_mul_of_dvd_right h 6))).symm
  have hl := w.factor_count.trans_le hc
  rw [(Nat.perm_primeFactorsList_mul (by decide : 6 ≠ 0) hu).length_eq,
    List.length_append, show (6:ℕ).primeFactorsList.length = 2 by decide +kernel] at hl
  have hb := six_bound hu hcop (by omega)
  have he := w.num
  rw [hk, mul_one, D_mul, show D 6 = 5 by decide +kernel] at he
  omega

theorem four (hc : n.primeFactors.card ≤ 4) :
    k = 1 ∧ ∃ p q : ℕ, p.Prime ∧ 5 < p ∧ q.Prime ∧ p^p = q+30 ∧ n = 30*q ∧ d = p^p := by
  have hk := w.one_of_lt_sixty (by omega)
  obtain ⟨p,hp,hpd⟩ := w.self_iff.mp hk
  obtain ⟨q,rfl⟩ := w.thirty_dvd hc
  have hq := (Nat.pos_of_mul_pos_left w.hn).ne'
  have hl := w.factor_count.trans_le hc
  rw [(Nat.perm_primeFactorsList_mul (by decide : 30 ≠ 0) hq).length_eq,
    List.length_append, show (30:ℕ).primeFactorsList.length = 3 by decide +kernel] at hl
  have he := w.num
  rw [hk, mul_one, D_mul, show D 30 = 31 by decide +kernel] at he
  have hd := w.hd
  have hp' := w.coprime.of_dvd (dvd_mul_right 30 q)
    (show p ∣ d by rw [hpd]; exact dvd_pow_self _ hp.ne_zero)
  rcases at_most_one hq (by omega) with rfl | hq'
  · rw [D_one] at he
    omega
  rw [D_prime hq'] at he
  exact ⟨hk,p,q,hp,prime_large hp (hp.coprime_iff_not_dvd.mp hp'.symm),hq',by omega,rfl,hpd⟩

end Solution

/-- Israel's construction from any positive solution of `D u = u + 1`. -/
theorem of_derivative_succ (hp : p.Prime) (hu : 0 < u) (hpc : p.Coprime u)
    (hd : D u = u+1) (hq : q.Prime) (he : p^p = q+u) : Solution (u*q) (p^p) 1 := by
  have hpq : p.Coprime q := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hpd : p ∣ q+u := he ▸ dvd_pow_self p hp.ne_zero
    exact hp.coprime_iff_not_dvd.mp hpc ((Nat.dvd_add_right h).mp hpd)
  refine ⟨Nat.mul_pos hu hq.pos, hp.one_lt.trans_le (Nat.le_pow hp.pos),
    (hpc.mul_right hpq).symm.pow_right _, by rw [D_prime_self hp, mul_one],?_⟩
  rw [D_mul, hd, D_prime hq, he]
  ring

theorem of_primes (hp : p.Prime) (hp' : 5 < p) (hq : q.Prime) (he : p^p = q+30) :
    Solution (30*q) (p^p) 1 ∧ (30*q).primeFactors.card = 4 := by
  have hsol := of_derivative_succ hp (by decide : 0 < 30) (large_coprime hp hp')
    (by decide +kernel) hq he
  refine ⟨hsol, ?_⟩
  rw [← hsol.factor_count, (Nat.perm_primeFactorsList_mul (by decide : 30 ≠ 0) hq.ne_zero).length_eq,
    List.length_append, Nat.primeFactorsList_prime hq, List.length_singleton]
  decide +kernel

theorem four_prime_classification :
    Solution n d k ∧ n.primeFactors.card ≤ 4 ↔
      k = 1 ∧ ∃ p q : ℕ, p.Prime ∧ 5 < p ∧ q.Prime ∧ p^p = q+30 ∧ n = 30*q ∧ d = p^p := by
  refine ⟨fun ⟨w,hc⟩ => w.four hc,?_⟩
  rintro ⟨rfl,p,q,hp,hp',hq,he,rfl,rfl⟩
  exact ⟨(of_primes hp hp' hq he).1,(of_primes hp hp' hq he).2.le⟩

theorem Solution.four_le (w : Solution n d k) : 4 ≤ n.primeFactors.card := by
  by_contra! h
  obtain ⟨_,p,q,hp,hp',hq,he,rfl,rfl⟩ := w.four h.le
  exact h.not_ge (of_primes hp hp' hq he).2.ge

end ArithmeticDerivative.UnitPreimages
