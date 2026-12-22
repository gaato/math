module

public import ArithmeticDerivative.Partial.Rational.Operator
public import ArithmeticDerivative.RationalDynamics.Ratios

/-!
# Density of homogeneous systems

Scaling an input by a rational unit at each of a finite list of primes
commutes with every operator supported on that list. Ratios of large
primes already give a dense set of positive scaling factors.
-/

@[expose] public section
namespace ArithmeticDerivative.PartialQ

open NumberTheory
open Finset

variable {p q : ℕ} {s : Finset ℕ} {c x : ℚ}

theorem off_prime (hs : PrimeSet s) (hp : p.Prime) (h : s.sup id < p) :
    Off s p := by
  refine ⟨by exact_mod_cast hp.ne_zero,fun q hq => ?_⟩
  have hl : q < p := lt_of_le_of_lt (Finset.le_sup (f := id) hq) h
  rw [padicValRat.of_nat,← Nat.factorization_def _ (hs _ hq),hp.factorization,
    Finsupp.single_eq_of_ne hl.ne,Nat.cast_zero]

theorem Off.div {d : ℚ} (hs : PrimeSet s) (hc : Off s c) (hd : Off s d) : Off s (c/d) := by
  refine ⟨div_ne_zero hc.1 hd.1,fun p hp => ?_⟩
  have : Fact p.Prime := ⟨hs _ hp⟩
  rw [padicValRat.div hc.1 hd.1,hc.2 _ hp,hd.2 _ hp,sub_self]

theorem off_dense (hs : PrimeSet s) : Dense {c : ℚ | Off s c} := by
  have H {a b : ℚ} (ha : 0 < b) (h : a < b) :
      ∃ c : ℚ, Off s c ∧ a < c ∧ c < b := by
    obtain ⟨u,hu,hb⟩ := exists_between (max_lt h ha)
    have hu' : 0 < u := (le_max_right ..).trans_lt hu
    obtain ⟨p,q,hp,hq,hp',hq',hl,hr⟩ := RationalDynamics.large_prime_ratio
      (show (0:ℝ) < u by exact_mod_cast hu') (show (u:ℝ) < (b:ℝ) by exact_mod_cast hb) (s.sup id)
    exact ⟨_,(off_prime hs hp hp').div hs (off_prime hs hq hq'),
      ((le_max_left ..).trans_lt hu).trans
        ((Rat.cast_lt (K := ℝ)).mp (by push_cast; exact hl)),
      (Rat.cast_lt (K := ℝ)).mp (by push_cast; exact hr)⟩
  rw [dense_iff_exists_between]
  intro a b hab
  by_cases hb : 0 < b
  · exact H hb hab
  obtain ⟨c,hc,h₁,h₂⟩ := H (show 0 < -a by linarith) (neg_lt_neg hab)
  exact ⟨-c,⟨neg_ne_zero.mpr hc.1,fun p hp => by rw [padicValRat.neg,hc.2 p hp]⟩,
    by linarith,by linarith⟩

theorem dense_of_off {P : ℚ → Prop} (hs : PrimeSet s) (hx : x ≠ 0)
    (h : ∀ c, Off s c → P (c*x)) : Dense {y : ℚ | P y} := by
  rw [dense_iff_inter_open]
  rintro U hu ⟨a,ha⟩
  have hv : ((fun y => y*x) ⁻¹' U).Nonempty :=
    ⟨a/x, by simpa [Set.mem_preimage, div_mul_cancel₀ _ hx]⟩
  obtain ⟨c,hc,ht⟩ := (off_dense hs).exists_mem_open
    (hu.preimage (continuous_id.mul continuous_const)) hv
  exact ⟨_,ht,h c hc⟩

namespace Op

/-- One witness gives density for a single homogeneous equation. -/
theorem homogeneous (F : Op) {a : ℚ} (hx : x ≠ 0) (h : F x = a*x) :
    Dense {y : ℚ | F y = a*y} := by
  apply dense_of_off F.primes hx
  intro c hc
  rw [F.scale hc,h,mul_left_comm]

theorem homogeneous_iff (F : Op) (a : ℚ) :
    Dense {y : ℚ | F y = a*y} ↔ ∃ x : ℚ, x ≠ 0 ∧ F x = a*x := by
  refine ⟨fun h => ?_, fun ⟨_,hx,he⟩ => F.homogeneous hx he⟩
  obtain ⟨x,hx,hl,_⟩ := h.exists_between zero_lt_one
  exact ⟨x,hl.ne',hx⟩

/-- A whole finite system has the same dichotomy. -/
theorem system {ι : Type*} (I : Finset ι) (F : ι → Op) (a : ι → ℚ)
    (hx : x ≠ 0) (h : ∀ i ∈ I, F i x = a i*x) :
    Dense {y : ℚ | ∀ i ∈ I, F i y = a i*y} := by
  classical
  let S := I.biUnion (fun i => (F i).support)
  have hs : PrimeSet S := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact (F i).primes _ hi
  apply dense_of_off hs hx
  intro c hc i hi
  have hu := hc.mono (show (F i).support ⊆ S from fun _ hp => mem_biUnion.mpr ⟨i,hi,hp⟩)
  rw [(F i).scale hu,h i hi,mul_left_comm]

variable {ι : Type*} (I : Finset ι) (F : ι → Op) (a : ι → ℚ) (j : ι → ℤ)

/-- Any single nonhomogeneous constraint bounds all the common solutions. -/
theorem finite_system (h : ∃ i ∈ I, a i ≠ 0 ∧ j i ≠ 1) :
    Set.Finite {x : ℚ | ∀ i ∈ I, F i x = a i*x^(j i)} := by
  obtain ⟨i,hi,ha,hj⟩ := h
  exact ((F i).uniform ha).subset fun x hx => ⟨_,hj,hx i hi⟩

/-- A finite system of power equations is either finite or dense,
with an exact test for the latter alternative. -/
theorem system_dense_iff :
    Dense {x : ℚ | ∀ i ∈ I, F i x = a i*x^(j i)} ↔
      (∀ i ∈ I, a i = 0 ∨ j i = 1) ∧
      ∃ x : ℚ, x ≠ 0 ∧ ∀ i ∈ I, F i x = a i*x^(j i) := by
  constructor
  · intro h
    obtain ⟨x,hx,hl,_⟩ := h.exists_between zero_lt_one
    refine ⟨fun i hi => ?_,x,hl.ne',hx⟩
    by_contra! h'
    exact h.infinite (finite_system I F a j ⟨i,hi,h'⟩)
  · rintro ⟨h,x,hx,he⟩
    have eq (y : ℚ) (i : ι) (hi : i ∈ I) : a i*y^(j i) = a i*y := by
      rcases h i hi with h|h <;> simp [h]
    have hd := system I F a hx (fun i hi => (he i hi).trans (eq x i hi))
    exact hd.mono fun y hy i hi => (hy i hi).trans (eq y i hi).symm

theorem finite_or_dense :
    Set.Finite {x : ℚ | ∀ i ∈ I, F i x = a i*x^(j i)} ∨
    Dense {x : ℚ | ∀ i ∈ I, F i x = a i*x^(j i)} := by
  rw [system_dense_iff]
  by_cases he : ∃ i ∈ I, a i ≠ 0 ∧ j i ≠ 1
  · exact .inl (finite_system I F a j he)
  push Not at he
  by_cases hx : ∃ x : ℚ, x ≠ 0 ∧ ∀ i ∈ I, F i x = a i*x^(j i)
  · exact .inr ⟨fun i hi => or_iff_not_imp_left.mpr (he i hi),hx⟩
  exact .inl ((Set.finite_singleton (0:ℚ)).subset fun x h =>
    Set.mem_singleton_iff.mpr (by_contra fun hn => hx ⟨x,hn,h⟩))

end Op

theorem Op.common_iff {F G : Op} (hF : F 1 = 0) (hG : G 1 = 0) (a b : ℚ) :
    Dense {x : ℚ | F x = a ∧ G x = b} ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor
    · by_contra ha
      exact h.infinite ((F.finite ha).subset fun _ hx => hx.1)
    · by_contra hb
      exact h.infinite ((G.finite hb).subset fun _ hx => hx.2)
  · rintro ⟨rfl,rfl⟩
    apply dense_of_off (F.primes.union G.primes) (one_ne_zero : (1:ℚ) ≠ 0)
    intro c hc
    rw [F.scale (hc.mono subset_union_left),G.scale (hc.mono subset_union_right),hF,hG,mul_zero]
    exact ⟨rfl,rfl⟩

theorem Op.dense_iff_zero {F : Op} (hF : F 1 = 0) (a : ℚ) :
    Dense {x : ℚ | F x = a} ↔ a = 0 := by
  simpa only [and_self] using Op.common_iff hF hF a a

@[simp] theorem dp_one (p : ℕ) : dp p 1 = 0 := by simp [dp]

@[simp] theorem dp_zero (p : ℕ) : dp p 0 = 0 := by simp [dp]

theorem simultaneous_dense_iff (hp : p.Prime) (hq : q.Prime) (a b : ℚ) :
    Dense {x : ℚ | dp p x = a ∧ dp q x = b} ↔ a = 0 ∧ b = 0 :=
  Op.common_iff (F := Op.axis p hp) (G := Op.axis q hq) (dp_one _) (dp_one _) a b

end ArithmeticDerivative.PartialQ
