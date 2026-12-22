module

public import ArithmeticDerivative.Partial.Rational.Quotient
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation at 0 and p for the first height cut

The factors with roots r and p - r have product one at both arguments.
This lets us increase the degrees by two at a time, keeping all roots
rational and preserving their prescribed valuations.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.PartialQ

open Finset Polynomial

/-- At the first height cut only dyadic even degrees lose a root.
The quadratic recovers that root as soon as height three is allowed. -/
def firstHeightLoss (p n B : ℕ) : ℕ :=
  if p = 2 ∧ Even n ∧ (4 ≤ n ∨ B < 3) then 1 else 0

namespace FirstHeight

variable {p e n : ℕ} {s t : Finset ℚ}

/-- A nonzero root on the required level, avoiding the spare root at one. -/
def level (p e : ℕ) (x : ℚ) : Prop :=
  x ≠ 0 ∧ x ≠ 1 ∧ padicValRat p x = -(e : ℤ)

/-- A split polynomial with constant coefficient one for nonzero roots. -/
def splitAt (s : Finset ℚ) : ℚ[X] := ∏ a ∈ s, (1 - C a⁻¹ * X)

theorem split_insert {a : ℚ} (ha : a ∉ s) :
    splitAt (insert a s) = (1 - C a⁻¹ * X) * splitAt s :=
  prod_insert ha

variable [hp : Fact p.Prime]

private theorem fresh (s : Finset ℚ) (e : ℕ) :
    ∃ a b : ℚ, a ∉ s ∧ b ∉ insert a s ∧ level p e a ∧ level p e b ∧ a+b = p := by
  let m (k : ℕ) := p * k + 1
  let u (k : ℕ) := -((m k : ℕ) : ℚ) / (p : ℚ)^e
  have hp' : 1 < (p : ℚ) := by exact_mod_cast hp.out.one_lt
  have hn : 0 < (p : ℚ)^e := pow_pos (zero_lt_one.trans hp') _
  have inj : Function.Injective u := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos (Nat.succ.inj
      (Nat.cast_injective (neg_injective ((div_left_inj₀ hn.ne').mp hij))))
  have inj' : Function.Injective (fun k => (p:ℚ) - u k) :=
    fun _ _ h => inj (sub_right_injective h)
  obtain ⟨k,hk⟩ := ((s.finite_toSet.preimage inj.injOn).union
    (s.finite_toSet.preimage inj'.injOn)).exists_notMem
  have hmk : padicNorm p (m k) = 1 := (padicNorm.nat_eq_one_iff _).mpr
    (fun h => hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p k)).mp h))
  have ha : u k < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos
    (by exact_mod_cast Nat.succ_pos (p*k))) hn
  have hb : 1 < (p:ℚ) - u k := by linarith
  have hv : padicValRat p (u k) = -(e : ℤ) := by
    rw [show u k = -(m k:ℚ) / (p:ℚ)^e from rfl,padicValRat.div (neg_ne_zero.mpr (val_unit hmk).1) hn.ne',
      padicValRat.neg,(val_unit hmk).2,padicValRat.pow,padicValRat.self hp.out.one_lt]
    simp
  refine ⟨u k,p-u k,fun h => hk (Or.inl h),?_,⟨ha.ne,by linarith,hv⟩,
    ⟨(zero_lt_one.trans hb).ne',hb.ne',?_⟩,by ring⟩
  · simp only [mem_insert]
    exact not_or.mpr ⟨by linarith,fun h => hk (Or.inr h)⟩
  rw [sub_eq_add_neg,padicValRat.add_eq_min (by rw [← sub_eq_add_neg]; exact (zero_lt_one.trans hb).ne')
    (Nat.cast_ne_zero.mpr hp.out.ne_zero) (neg_ne_zero.mpr ha.ne) (by
      rw [padicValRat.self hp.out.one_lt,padicValRat.neg,hv]; omega),
    padicValRat.self hp.out.one_lt,padicValRat.neg,hv,min_eq_right (by omega)]

private theorem grow (hs : ∀ a ∈ s, level p e a) (k : ℕ) :
    ∃ t : Finset ℚ, t.card = s.card + 2*k ∧ (∀ x ∈ t, level p e x) ∧
      (splitAt t).eval (p:ℚ) = (splitAt s).eval (p:ℚ) := by
  induction k with
  | zero => exact ⟨s,by simp,hs,rfl⟩
  | succ k ih =>
    obtain ⟨t,hc,hu,he⟩ := ih
    obtain ⟨a,b,ha,hb,hva,hvb,h⟩ := fresh (p := p) t e
    refine ⟨insert b (insert a t),?_,?_,?_⟩
    · rw [card_insert_of_notMem hb,card_insert_of_notMem ha]
      omega
    · simp only [forall_mem_insert]
      exact ⟨hvb,hva,hu⟩
    · rw [split_insert hb,split_insert ha]
      simp only [eval_mul,eval_sub,eval_one,eval_C,eval_X]
      rw [← mul_assoc,show (1-b⁻¹*p)*(1-a⁻¹*p) = (1:ℚ) by
        have := hva.1
        have := hvb.1
        rw [← h]
        field_simp
        ring,one_mul,he]

private theorem odd_seed :
    ∃ s : Finset ℚ, s.card = 1 ∧ (∀ a ∈ s, level p 0 a) ∧
      ((p:ℚ)+1) * (splitAt s).eval (p:ℚ) = 1 := by
  have hp' : 1 < (p:ℚ) := by exact_mod_cast hp.out.one_lt
  have hv : padicNorm p ((p:ℚ)+1) = 1 := by
    exact_mod_cast (padicNorm.nat_eq_one_iff (p := p) (p+1)).mpr
      (fun h => hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp h))
  refine ⟨{(p:ℚ)+1},card_singleton _,?_,?_⟩
  · simp only [mem_singleton,forall_eq,level,Nat.cast_zero,neg_zero]
    exact ⟨(val_unit hv).1,by linarith,(val_unit hv).2⟩
  simp [splitAt]
  field_simp
  ring

/-- Two unit roots interpolate the required value for either one
negative root (odd p) or one spare unit root (p = 2). -/
private theorem even_seed (b : ℕ) (hb : ¬p ∣ p+2+b)
    (hne : (p+1)^2 ≠ p+2+b) :
    ∃ s : Finset ℚ, s.card = 2 ∧ (∀ a ∈ s, level p 0 a) ∧
      ((p:ℚ)+1) * (splitAt s).eval (p:ℚ) = 1 - (b:ℚ)*p := by
  let y : ℚ := (p+1)^2 / (p+2+(b:ℚ))
  have hy : 0 < y := by unfold y; positivity
  have hv : padicNorm p y = 1 := by
    have h₁ : padicNorm p (((p:ℚ)+1)^2) = 1 := by
      have h' : ¬p ∣ p+1 := fun h =>
        hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp h)
      rw [sq,padicNorm.mul]
      have hh : padicNorm p ((p:ℚ)+1) = 1 := by
        exact_mod_cast (padicNorm.nat_eq_one_iff _).mpr h'
      rw [hh,one_mul]
    have h₂ : padicNorm p ((p:ℚ)+2+b) = 1 := by
      exact_mod_cast (padicNorm.nat_eq_one_iff (p := p) _).mpr hb
    rw [show y = ((p:ℚ)+1)^2 / (p+2+(b:ℚ)) from rfl,padicNorm.div,h₁,h₂,div_one]
  have hn : y ≠ 1 := by
    unfold y
    rw [Ne,div_eq_iff (by positivity),one_mul]
    exact_mod_cast hne
  have nn : (-1:ℚ) ∉ ({y} : Finset ℚ) := by simp only [mem_singleton]; linarith
  refine ⟨{-1,y},by rw [card_insert_of_notMem nn,card_singleton],?_,?_⟩
  · simp only [forall_mem_insert,mem_singleton,forall_eq,level,Nat.cast_zero,neg_zero]
    exact ⟨by norm_num,hy.ne',hn,(val_unit hv).2⟩
  rw [split_insert nn]
  simp [splitAt,y]
  field_simp
  ring

/-- Match the values at p. The extra factor 1 - X in the dyadic
even case consumes one degree but supplies no negative-valuation root. -/
theorem interpolate {B : ℕ} (hn : 2 ≤ n) (hn₂ : p = 2 → n = 2 → B < 3) :
    ∃ s t : Finset ℚ, s.card = n ∧ t.card + firstHeightLoss p n B + 1 = n ∧
      (∀ a ∈ s, level p 0 a) ∧ (∀ b ∈ t, level p p b) ∧
      ((p:ℚ)+1) * (splitAt s).eval (p:ℚ) =
        (splitAt t).eval (p:ℚ) * (1-(p:ℚ))^firstHeightLoss p n B := by
  rcases Nat.even_or_odd n with he|ho
  · by_cases h : p = 2
    · subst p
      have hd : 4 ≤ n ∨ B < 3 := by
        have := hn₂ rfl
        have := Nat.even_iff.mp he
        omega
      have hl : firstHeightLoss 2 n B = 1 := ite_eq_left ⟨rfl,he,hd⟩
      obtain ⟨s,hs,hu,hv⟩ := even_seed (p := 2) 1 (by decide) (by decide)
      obtain ⟨s',hs',hu',hv'⟩ := grow hu ((n-2)/2)
      obtain ⟨t,ht,ht',hw⟩ := grow (s := ∅) (p := 2) (e := 2) (by simp) ((n-2)/2)
      rw [card_empty] at ht
      rw [Nat.even_iff] at he
      refine ⟨s',t,by omega,by omega,hu',ht',?_⟩
      rw [hl,hv',hw,hv]
      simp [splitAt]
    have hp₃ : 3 ≤ p := by have := hp.out.two_le; omega
    have hl : firstHeightLoss p n B = 0 := ite_eq_right (by simp [h])
    have hnd : ¬p ∣ p+2+p^p := by
      intro hdiv
      have hd : p ∣ 2 := (Nat.dvd_add_right (dvd_refl p)).mp
        ((Nat.dvd_add_left (dvd_pow_self p hp.out.ne_zero)).mp hdiv)
      exact (Nat.le_of_dvd (by decide) hd).not_gt hp₃
    have hne : (p+1)^2 ≠ p+2+p^p := by
      have hc : p^3 ≤ p^p := Nat.pow_le_pow_right hp.out.pos hp₃
      nlinarith [Nat.mul_le_mul_right (p^2) hp₃]
    obtain ⟨s,hs,hu,hv⟩ := even_seed (p := p) (p^p) hnd hne
    obtain ⟨s',hs',hu',hv'⟩ := grow hu ((n-2)/2)
    have hr : ∀ a ∈ ({((p:ℚ)^p)⁻¹} : Finset ℚ), level p p a := by
      have hp' : 1 < (p:ℚ)^p := one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) hp.out.ne_zero
      intro a ha
      rw [mem_singleton.mp ha]
      refine ⟨inv_ne_zero (zero_lt_one.trans hp').ne',(inv_lt_one_of_one_lt₀ hp').ne,?_⟩
      rw [padicValRat.inv,padicValRat.pow,padicValRat.self hp.out.one_lt,mul_one]
    obtain ⟨t,ht,ht',hw⟩ := grow hr ((n-2)/2)
    rw [card_singleton] at ht
    rw [Nat.even_iff] at he
    refine ⟨s',t,by omega,by omega,hu',ht',?_⟩
    rw [hl,hv',hw,hv]
    simp [splitAt]
  have hl : firstHeightLoss p n B = 0 := ite_eq_right (fun h => (Nat.not_even_iff_odd.mpr ho) h.2.1)
  obtain ⟨s,hs,hu,hv⟩ := odd_seed (p := p)
  obtain ⟨s',hs',hu',hv'⟩ := grow hu (n/2)
  obtain ⟨t,ht,ht',hw⟩ := grow (s := ∅) (p := p) (e := p) (by simp) (n/2)
  rw [card_empty] at ht
  obtain ⟨i,hi⟩ := ho
  refine ⟨s',t,by omega,by omega,hu',ht',?_⟩
  rw [hl,hv',hw,hv]
  simp [splitAt]

end FirstHeight
end ArithmeticDerivative.PartialQ
