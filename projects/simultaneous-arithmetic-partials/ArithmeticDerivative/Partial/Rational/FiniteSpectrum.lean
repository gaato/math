module

public import ArithmeticDerivative.Partial.Rational.Spectrum
public import NumberTheory.ValuationEquations.FiniteFamily
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FieldSimp

/-!
# Multiplicities along rational lines at any finite set of primes

A nonzero direction with both signs has spectrum {0,1,2}. All other
nonzero directions have the full spectrum, including on coordinate
hyperplanes. Every admissible multiplicity occurs densely.
-/

@[expose] public section
namespace ArithmeticDerivative.PartialQ
open NumberTheory NumberTheory.ValuationEquations Finset

variable {s : Finset ℕ} {p q : ℕ} {a : ℕ → ℚ} {c : ℚ}

/-- Fiber at the target vector c a restricted to s. -/
def joint (s : Finset ℕ) (a : ℕ → ℚ) (c : ℚ) : Set ℚ :=
  {x | ∀ p ∈ s, dp p x = c * a p}

theorem joint_finite (hs : PrimeSet s) (ha : ∃ p ∈ s, a p ≠ 0) (hc : c ≠ 0) :
    (joint s a c).Finite := by
  obtain ⟨p,hp,h⟩ := ha
  exact (fiber_finite (hs p hp) (hs p hp)
    (Or.inl (mul_ne_zero hc h) : c*a p ≠ 0 ∨ c*a p ≠ 0)).subset fun _ hx =>
    ⟨hx p hp,hx p hp⟩

theorem joint_two (hs : PrimeSet s) (hp : p ∈ s) (hq : q ∈ s)
    (h : a p * a q < 0) (hc : c ≠ 0) : (joint s a c).ncard ≤ 2 := by
  have h' : (c*a p)*(c*a q) < 0 := by
    rw [mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hc) h
  have hf := fiber_finite (hs p hp) (hs q hq)
    (Or.inl (left_ne_zero_of_mul h'.ne) : c*a p ≠ 0 ∨ c*a q ≠ 0)
  have hsub : joint s a c ⊆ fiber p q (c*a p) (c*a q) := fun _ hx => ⟨hx p hp,hx q hq⟩
  exact (Set.ncard_le_ncard hsub hf).trans
    (opposite_two (hs p hp) (hs q hq) h')

/-- Clear all denominators and then divide by the common gcd. -/
private theorem primitive_direction (x : ℕ → ℚ) (hp : p ∈ s) (hx : x p ≠ 0) :
    ∃ (A u : ℕ → ℤ) (d : ℚ), d ≠ 0 ∧ 0 < A p ∧
      (∑ i ∈ s, A i * u i) = 1 ∧ ∀ i ∈ s, x i = d * A i := by
  let D := ∏ i ∈ s, (x i).den
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (x i).den_ne_zero
  have hd : (D:ℚ) ≠ 0 := by exact_mod_cast hD
  have aux (i) (hi : i ∈ s) : ∃ m : ℤ, x i * D = m := by
    obtain ⟨t,ht⟩ : (x i).den ∣ D := dvd_prod_of_mem (fun j => (x j).den) hi
    refine ⟨(x i).num * t,?_⟩
    rw [ht,Nat.cast_mul,← mul_assoc,Int.cast_mul,Int.cast_natCast,
      (div_eq_iff (by exact_mod_cast (x i).den_ne_zero : ((x i).den:ℚ) ≠ 0)).mp
        (x i).num_div_den]
  choose! m hm using aux
  let g := s.gcd m
  have hg : g ≠ 0 := by
    intro hz
    have he := hm p hp
    rw [gcd_eq_zero_iff.mp hz p hp,Int.cast_zero] at he
    exact mul_ne_zero hx hd he
  let A (i : ℕ) := m i / g
  have hA (i) (hi : i ∈ s) : g * A i = m i := Int.mul_ediv_cancel' (gcd_dvd hi)
  obtain ⟨u,hu⟩ := s.gcd_eq_sum_mul m
  have hsum : (∑ i ∈ s, A i * u i) = 1 := by
    apply mul_left_cancel₀ hg
    rw [mul_one,mul_sum]
    apply Eq.trans _ hu.symm
    exact sum_congr rfl fun i hi => by rw [← mul_assoc,hA i hi]
  have he (i) (hi : i ∈ s) : x i = (g:ℚ)/D * A i := by
    rw [div_mul_eq_mul_div,eq_div_iff hd,← Int.cast_mul,hA i hi,hm i hi]
  have hne : A p ≠ 0 := by
    intro h
    exact hx (by rw [he p hp,h,Int.cast_zero,mul_zero])
  have hd' : (g:ℚ)/D ≠ 0 := div_ne_zero (by exact_mod_cast hg) hd
  rcases hne.lt_or_gt with h|h
  · refine ⟨-A,-u,-((g:ℚ)/D),neg_ne_zero.mpr hd',neg_pos.mpr h,?_,?_⟩
    · simpa using hsum
    intro i hi
    simpa using he i hi
  exact ⟨A,u,_,hd',h,hsum,he⟩

/-- Simultaneously prescribe all the valuations of a nonzero scale. -/
theorem assign_family (hs : PrimeSet s) (T : ℕ → ℤ) :
    ∃ d : ℚ, d ≠ 0 ∧ ∀ p ∈ s, padicValRat p d = T p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert q s hq ih =>
    obtain ⟨d,hd,hv⟩ := ih (fun i hi => hs i (mem_insert_of_mem hi))
    have hq' := hs q (mem_insert_self q s)
    let j := T q - padicValRat q d
    have hu : (q:ℚ)^j ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hq'.ne_zero)
    refine ⟨_,mul_ne_zero hd hu,fun p hp => ?_⟩
    have hp' := hs p hp
    have : Fact p.Prime := ⟨hp'⟩
    rw [padicValRat.mul hd hu,padicValRat.zpow]
    rcases mem_insert.mp hp with rfl|hp
    · rw [padicValRat.self hp'.one_lt,mul_one]
      exact add_sub_cancel _ _
    rw [other_val hp' hq' (by rintro rfl; contradiction),mul_zero,add_zero,hv p hp]

private theorem joint_bij {A u : ℕ → ℤ} {d : ℚ} (hs : PrimeSet s)
    (hsum : (∑ i ∈ s, A i * u i) = 1) (hd : d ≠ 0) (hc : c ≠ 0)
    (he : ∀ p ∈ s, (p:ℚ) * a p = d * A p) :
    Set.BijOn (fun t : ℤ => c/t) (jointNodes s A (fun p => padicValRat p c))
      (joint s a (c/d)) := by
  have hr (p) (hp : p ∈ s) : c/d * a p = A p*c/p := by
    have hn : (p:ℚ) ≠ 0 := by exact_mod_cast (hs p hp).ne_zero
    field_simp
    simpa only [mul_comm] using he p hp
  refine ⟨fun t ht p hp => (hr p hp).symm ▸ (component (hs p hp) hc ht.1).mpr
    (ht.2 p hp),?_,?_⟩
  · intro t _ v _ heq
    simpa only [div_eq_mul_inv,mul_right_inj' hc,inv_inj,Int.cast_inj] using heq
  intro x hx
  let t := ∑ p ∈ s, padicValRat p x * u p
  have ht : x*t = c := by
    have h₁ : (∑ p ∈ s, (A p:ℚ) * u p) = 1 := by exact_mod_cast hsum
    unfold t
    rw [Int.cast_sum,mul_sum]
    calc
      _ = ∑ p ∈ s, (A p:ℚ) * u p * c := by
        apply sum_congr rfl
        intro p hp
        have h₂ := hx p hp
        rw [hr p hp,dp_scaled (hs p hp)] at h₂
        rw [Int.cast_mul,← mul_assoc,h₂,mul_right_comm]
      _ = c := by rw [← sum_mul,h₁,one_mul]
  have hn : t ≠ 0 := fun hz => hc (by simp [← ht,hz])
  have heq : c/t = x := (div_eq_iff (by exact_mod_cast hn : (t:ℚ) ≠ 0)).mpr ht.symm
  refine ⟨t,⟨hn,fun p hp => ?_⟩,heq⟩
  apply (component (hs p hp) hc hn).mp
  rw [heq,hx p hp,hr p hp]

/-- The sign criterion for any finite number of prescribed components.
It includes zero components, provided the direction is nonzero. -/
theorem joint_spectrum (hs : PrimeSet s) (ha : ∃ p ∈ s, a p ≠ 0) (k : ℕ) :
    (∃ c : ℚ, c ≠ 0 ∧ (joint s a c).ncard = k) ↔
      (∀ p ∈ s, ∀ q ∈ s, 0 ≤ a p * a q) ∨ k ≤ 2 := by
  constructor
  · rintro ⟨c,hc,rfl⟩
    refine or_iff_not_imp_left.mpr fun h => ?_
    push Not at h
    obtain ⟨p,hp,q,hq,h⟩ := h
    exact joint_two hs hp hq h hc
  intro hk
  obtain ⟨p,hp,hn⟩ := ha
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast (hs p hp).ne_zero
  obtain ⟨A,u,d,hd,hA,hsum,he⟩ :=
    primitive_direction (fun i => (i:ℚ) * a i) hp (mul_ne_zero hp' hn)
  have hh : ∃ T : ℕ → ℤ, (jointNodes s A T).ncard = k := by
    by_cases h : ∀ i ∈ s, 0 ≤ A i
    · obtain ⟨T,_,hT⟩ := nonnegative_spectrum hs ⟨p,hp,hA⟩ h k 0
      exact ⟨_,hT⟩
    push Not at h
    obtain ⟨q,hq,hB⟩ := h
    apply (mixed_spectrum hs hp hq hA hB k).mpr
    refine hk.resolve_left fun hv => ?_
    have h₁ : 0 ≤ (p:ℚ) * a p * (q * a q) := by
      rw [mul_mul_mul_comm]
      exact mul_nonneg (by positivity) (hv p hp q hq)
    change ∀ i ∈ s, (i:ℚ) * a i = d * A i at he
    rw [he p hp,he q hq,mul_mul_mul_comm] at h₁
    exact h₁.not_gt (mul_neg_of_pos_of_neg (mul_self_pos.mpr hd)
      (by exact_mod_cast mul_neg_of_pos_of_neg hA hB))
  obtain ⟨T,hT⟩ := hh
  obtain ⟨c,hc,hv⟩ := assign_family hs T
  refine ⟨_,div_ne_zero hc hd,?_⟩
  rw [← (joint_bij hs hsum hd hc he).ncard_eq]
  have heq : jointNodes s A (fun p => padicValRat p c) = jointNodes s A T := by
    ext t
    simp only [jointNodes,Set.mem_ofPred_eq]
    exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp => by rw [hv p hp]
  rwa [heq]

/-- Every allowed count occurs densely in the parameter c. -/
theorem joint_spectrum_dense (hs : PrimeSet s) (ha : ∃ p ∈ s, a p ≠ 0) (k : ℕ) :
    Dense {c : ℚ | c ≠ 0 ∧ (joint s a c).ncard = k} ↔
      (∀ p ∈ s, ∀ q ∈ s, 0 ≤ a p * a q) ∨ k ≤ 2 := by
  rw [← joint_spectrum hs ha k]
  refine ⟨fun hd => hd.nonempty,?_⟩
  rintro ⟨d,hd,hk⟩
  apply spread (S := joint s a) hs hd hk
  intro c hc x
  simp only [joint,Set.mem_ofPred_eq]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  have he : dp p (c*x) = c*dp p x := (Op.axis p (hs p hp)).scale
    (hc.mono (by change ({p} : Finset ℕ) ⊆ _; simpa using hp)) x
  rw [he,mul_assoc,mul_right_inj' hc.1]

end ArithmeticDerivative.PartialQ
