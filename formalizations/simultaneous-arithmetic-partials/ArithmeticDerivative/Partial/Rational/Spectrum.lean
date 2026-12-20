module

public import Units
public import ArithmeticDerivative.Partial.Rational.Minimum
public import ArithmeticDerivative.Partial.Rational.Positive

/-!
# The complete multiplicity spectrum on each rational line

At distinct primes, with a nonzero direction, precisely the opposite-sign
lines have a bounded number of inputs. Every attainable multiplicity is
attained densely on its line.
-/

@[expose] public section
namespace ArithmeticDerivative.PartialQ

open NumberTheory NumberTheory.ValuationEquations
open Finset

variable {p q k : ℕ} {a b c d : ℚ} {s : Finset ℕ}

/-- Respecting multiplication by local units transfers one exact fiber
to a dense set of parameters. -/
theorem spread {S : ℚ → Set ℚ} (hs : PrimeSet s) (hd : d ≠ 0)
    (hk : (S d).ncard = k) (h : ∀ c, Off s c → ∀ x, c*x ∈ S (c*d) ↔ x ∈ S d) :
    Dense {y : ℚ | y ≠ 0 ∧ (S y).ncard = k} := by
  apply dense_of_off hs hd
  intro c hc
  have hb : Set.BijOn (fun x => c*x) (S d) (S (c*d)) := by
    refine ⟨fun x hx => (h c hc x).mpr hx,(mul_right_injective₀ hc.1).injOn,?_⟩
    intro x hx
    have he := mul_div_cancel₀ x hc.1
    exact ⟨x/c,(h c hc _).mp (by rwa [he]),he⟩
  exact ⟨mul_ne_zero hc.1 hd,hb.ncard_eq.symm.trans hk⟩

theorem Op.multiplicity (F : Op) (hd : d ≠ 0) (hk : Set.ncard {x : ℚ | F x = d} = k) :
    Dense {y : ℚ | y ≠ 0 ∧ Set.ncard {x : ℚ | F x = y} = k} := by
  apply spread (S := fun y => {x : ℚ | F x = y}) F.primes hd hk
  intro c hc x
  simp only [Set.mem_ofPred_eq,F.scale hc,mul_right_inj' hc.1]

theorem exact_dense (hp : p.Prime) (k : ℕ) :
    Dense {y : ℚ | y ≠ 0 ∧ Set.ncard {x : ℚ | dp p x = y} = k} := by
  obtain ⟨d,hd,_,h⟩ := (least_height hp k).1
  exact (Op.axis p hp).multiplicity hd h

theorem family_dense (h : Primitive p) (hp : 1 < p) (k : ℕ) :
    Dense {c : ℚ | c ≠ 0 ∧ (family p c).ncard = k} := by
  have hs : PrimeSet p.primeFactors := fun _ hm => (Nat.mem_primeFactors.mp hm).1
  have hn : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hp).ne'
  apply spread (S := family p) hs (pow_ne_zero _ hn) (h.exact hp k)
  intro c hc x
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  have he : dp q (c*x) = c*dp q x := (Op.axis q (hs q hq)).scale
    (hc.mono (singleton_subset_iff.mpr hq)) x
  rw [he,mul_left_comm _ c,mul_div_assoc,mul_right_inj' hc.1]

theorem fiber_swap (p q : ℕ) (a b : ℚ) : fiber p q a b = fiber q p b a := by
  ext
  exact and_comm

private theorem direction_exists (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : a ≠ 0) (hk : 0 ≤ a*b ∨ k ≤ 2) :
    ∃ c : ℚ, c ≠ 0 ∧ (fiber p q (c*a) (c*b)).ncard = k := by
  obtain ⟨A,B,c,hA,h,hc,he,hf,_,hb⟩ := direction hp hq ha b
  obtain ⟨d,hd,hk'⟩ := ray_attain hp hq hpq h hA k
    (hk.imp_left fun hg => le_of_not_gt (mt hb.mp hg.not_gt))
  refine ⟨d/c,div_ne_zero hd hc,?_⟩
  rw [he,hf,show d/c*(A*c/p) = A*d/p by field_simp,
    show d/c*(B*c/q) = B*d/q by field_simp]
  exact hk'

/-- Scaling both targets by the same nonzero rational, we can realize
arbitrary counts, except that opposite signs allow only zero, one and two. -/
theorem spectrum (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h : a ≠ 0 ∨ b ≠ 0) (k : ℕ) :
    (∃ c : ℚ, c ≠ 0 ∧ (fiber p q (c*a) (c*b)).ncard = k) ↔ 0 ≤ a*b ∨ k ≤ 2 := by
  constructor
  · rintro ⟨c,hc,rfl⟩
    refine or_iff_not_imp_left.mpr fun hn => opposite_two hp hq ?_
    rw [mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hc) (lt_of_not_ge hn)
  intro hk
  rcases h with ha|hb
  · exact direction_exists hp hq hpq ha hk
  obtain ⟨c,hc,he⟩ := direction_exists hq hp hpq.symm hb (b := a) (k := k)
    (by rwa [mul_comm])
  exact ⟨c,hc,by rw [fiber_swap,he]⟩

/-- Every admissible multiplicity occurs in every open interval of
scale factors. The excluded pair (0,0) has a dense infinite fiber. -/
theorem spectrum_dense (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h : a ≠ 0 ∨ b ≠ 0) (k : ℕ) :
    Dense {c : ℚ | c ≠ 0 ∧ (fiber p q (c*a) (c*b)).ncard = k} ↔ 0 ≤ a*b ∨ k ≤ 2 := by
  rw [← spectrum hp hq hpq h k]
  refine ⟨fun hd => hd.nonempty,?_⟩
  rintro ⟨d,hd,hk⟩
  have hs : PrimeSet {p,q} := by simp [PrimeSet,hp,hq]
  apply spread (S := fun c => fiber p q (c*a) (c*b)) hs hd hk
  intro c hc x
  have h₁ : dp p (c*x) = c*dp p x :=
    (Op.axis p hp).scale (hc.mono (by change ({p} : Finset ℕ) ⊆ _; simp)) x
  have h₂ : dp q (c*x) = c*dp q x :=
    (Op.axis q hq).scale (hc.mono (by change ({q} : Finset ℕ) ⊆ _; simp)) x
  simp only [fiber,Set.mem_ofPred_eq,h₁,h₂,mul_assoc c d,mul_right_inj' hc.1]

/-- All rational count levels for one axis occur at arbitrarily large
positive integer targets, even restricting the targets to powers of p. -/
theorem powers_exact (hp : p.Prime) (k L : ℕ) :
    ∃ n : ℕ, L ≤ n ∧ Set.ncard {x : ℚ | dp p x = (p:ℚ)^n} = k := by
  obtain ⟨T,hT,_,he,_⟩ := prescribe hp.one_lt (by decide : 0 < 1)
    (Nat.coprime_one_right _) (record p k) 0 L
  have hn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨T-1,by omega,?_⟩
  rw [ncard hp (pow_ne_zero _ hn),← zpow_natCast,level_pow hp,
    show ((T-1:ℕ):ℤ)+1 = T by omega,he,record_card hp.one_lt]

end ArithmeticDerivative.PartialQ
