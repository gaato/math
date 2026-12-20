module

public import ArithmeticDerivative.Pasten.Radical
public import NumberTheory.Schinzel.Hypothesis
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith

/-!
# A family attaining square-root order

If p and (p²+1)/2 are prime then the minimum for 1 + p² is exactly
(p+1)/2. Only the infinitude claim uses Schinzel's hypothesis H.
-/

public section
namespace ArithmeticDerivative.Pasten

variable {p q B : ℕ}

private theorem pair_order (hp : p.Prime) (he : 1+p^2 = 2*q) :
    2 < p ∧ p < q := by
  have h₂ := hp.two_le
  have ht : p ≠ 2 := by rintro rfl; norm_num at he; omega
  constructor
  · omega
  nlinarith

private theorem pair_eq (hp : p.Prime) (hq : q.Prime) (he : 1+p^2 = 2*q)
    (f : ℕ → ℤ) : AdditiveAt 1 (p^2) f ↔ 2*(p:ℤ)*f p = q*f 2 + 2*f q := by
  rw [AdditiveAt,deriv_one,zero_add,he,sq,deriv_mul,deriv_mul,
    deriv_prime _ hp,deriv_prime _ Nat.prime_two,deriv_prime _ hq,Nat.cast_ofNat]
  ring_nf

private theorem pair_w (hp : p.Prime) (f : ℕ → ℤ) :
    W 1 (p^2) f ≠ 0 ↔ f p ≠ 0 := by
  rw [W,deriv_one,mul_zero,sub_zero,Nat.cast_one,one_mul,sq,deriv_mul,
    deriv_prime _ hp,← two_mul]
  simp [hp.ne_zero]

private theorem pair_lower (hp : p.Prime) (hq : q.Prime) (he : 1+p^2 = 2*q)
    (h : Small 1 (p^2) B) : (p+1)/2 ≤ B := by
  obtain ⟨f,hf,ha,hw⟩ := h
  obtain ⟨hp',hq'⟩ := pair_order hp he
  have ho := Nat.coprime_two_left.mpr (hq.odd_of_ne_two (by omega))
  have hh := (pair_eq hp hq he f).mp ha
  have hz := (pair_w hp f).mp hw
  obtain ⟨t,ht⟩ := ho.isCoprime.dvd_of_dvd_mul_left (show (↑(2:ℕ):ℤ) ∣ q*f 2 by
    rw [show (q:ℤ)*f 2 = 2*p*f p - 2*f q by omega]
    push_cast
    exact ⟨(p:ℤ)*f p - f q,by ring⟩)
  rw [ht,Nat.cast_ofNat] at hh
  have ht' : (p:ℤ)*f p = q*t + f q := by linarith only [hh]
  have hb := hf q
  by_cases hzero : t = 0
  · rw [hzero,mul_zero,zero_add] at ht'
    rw [← ht',Int.natAbs_mul,Int.natAbs_natCast] at hb
    have := (Nat.le_mul_of_pos_right p (Int.natAbs_pos.mpr hz)).trans hb
    omega
  have ht'' : (q:ℤ)*t = p*f p - f q := by omega
  have hlt := Int.natAbs_sub_le ((p:ℤ)*f p) (f q)
  rw [← ht'',Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at hlt
  have hu : q ≤ p*B+B :=
    (Nat.le_mul_of_pos_right q (Int.natAbs_pos.mpr hzero)).trans
      (hlt.trans (Nat.add_le_add (Nat.mul_le_mul_left p (hf p)) hb))
  by_contra! h
  have : 2*B+1 ≤ p := by omega
  nlinarith only [this,he,hu]

private theorem pair_upper (hp : p.Prime) (hq : q.Prime) (he : 1+p^2 = 2*q) :
    Small 1 (p^2) ((p+1)/2) := by
  obtain ⟨hp',hq'⟩ := pair_order hp he
  obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
  let f (r : ℕ) : ℤ := if r = 2 then 2 else if r = p then t+1 else if r = q then t else 0
  have h₁ : f p = t+1 := by simp [f,show p ≠ 2 by omega]
  have h₂ : f 2 = 2 := by simp [f]
  have h₃ : f q = t := by simp [f,show q ≠ 2 by omega,hq'.ne']
  refine ⟨f,fun r => ?_,(pair_eq hp hq he f).mpr ?_,(pair_w hp f).mpr ?_⟩
  · unfold f
    split_ifs <;> omega
  · rw [h₁,h₂,h₃]
    have he' : 1+(p:ℤ)^2 = 2*q := by exact_mod_cast he
    have ht' : (p:ℤ) = 2*t+1 := by exact_mod_cast ht
    nlinarith only [he',ht']
  · omega

theorem energy_prime_pair (hp : p.Prime) (hq : q.Prime) (he : 1+p^2 = 2*q) :
    energy 1 (p^2) = ↑((p+1)/2 : ℕ) := by
  have hu := energy_le_iff.mpr (pair_upper hp hq he)
  refine le_antisymm hu ?_
  obtain ⟨e,he'⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hu)
  rw [← he']
  exact WithTop.coe_le_coe.mpr (pair_lower hp hq he (energy_le_iff.mp he'.ge))

theorem nonexceptional_pair (hp : p.Prime) (hq : q.Prime) (he : 1+p^2 = 2*q) :
    Nonexceptional 1 (p^2) := by
  refine fun _ => ⟨Nat.not_prime_one,?_,?_⟩
  · rw [sq]
    exact Nat.not_prime_mul hp.ne_one hp.ne_one
  rw [he]
  exact Nat.not_prime_mul (by decide) hq.ne_one

open NumberTheory Polynomial

namespace Pair
noncomputable section

private def first : ℤ[X] := 2*X+1
private def second : ℤ[X] := 2*X^2+2*X+1
private def forms := [first,second]

private theorem local_condition (l : ℕ) (hl : l.Prime) :
    ∃ u : ℕ, ¬ (l : ℤ) ∣ forms.prod.eval (u : ℤ) := by
  refine ⟨0,?_⟩
  simpa [forms,first,second] using
    (mt Int.natCast_dvd_natCast.mp hl.not_dvd_one)

private theorem conditions (f : ℤ[X]) (hf : f ∈ forms) :
    0 < f.natDegree ∧ 0 < f.leadingCoeff ∧ Irreducible f := by
  have hm := hf
  simp only [forms,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  case' inl => apply SchinzelH.check_form local_condition hf 1 2 3 Nat.prime_three
  case' inr => apply SchinzelH.check_form local_condition hf 2 2 3 Nat.prime_three
  all_goals first
    | exact Or.inl rfl
    | decide +kernel
    | simp only [first,second]; compute_degree!
    | right
      simp only [IsRoot,second,Polynomial.map_add,Polynomial.map_mul,
        Polynomial.map_ofNat,Polynomial.map_X,Polynomial.map_pow,Polynomial.map_one,
        eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one]
      decide +kernel

theorem primes (h : SchinzelH) (M : ℕ) :
    ∃ p q : ℕ, M < p ∧ p.Prime ∧ q.Prime ∧ 1+p^2 = 2*q := by
  obtain ⟨t,ht,he⟩ := h forms conditions local_condition M
  refine ⟨2*t+1,2*t^2+2*t+1,by omega,?_,?_,by ring⟩
  · exact SchinzelH.prime_eval he first (by simp [forms]) _ (by simp [first])
  exact SchinzelH.prime_eval he second (by simp [forms]) _ (by simp [second])

end
end Pair

/-- Under H there are arbitrarily large admissible sums with
`E > sqrt(c)/2`. In particular no smaller uniform exponent can work. -/
theorem sharp_of_schinzel (h : SchinzelH) (M : ℕ) :
    ∃ b e : ℕ, M < b ∧ Nonexceptional 1 b ∧ energy 1 b = ↑e ∧ 1+b < 4*e^2 := by
  obtain ⟨p,q,hp',hp,hq,he⟩ := Pair.primes h M
  obtain ⟨t,ht⟩ := hp.odd_of_ne_two (pair_order hp he).1.ne'
  refine ⟨p^2,(p+1)/2,hp'.trans_le (by nlinarith),nonexceptional_pair hp hq he,
    energy_prime_pair hp hq he,?_⟩
  rw [show (p+1)/2 = t+1 by omega,ht]
  have : 0 < t := by have := hp.two_le; omega
  nlinarith

end ArithmeticDerivative.Pasten
