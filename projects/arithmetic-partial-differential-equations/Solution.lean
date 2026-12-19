module

public import Mathlib.Topology.Instances.Rat
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Operators
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial equations in arithmetic partial derivatives on the rationals

Take rational scalar maps and partial derivatives, and close under sums,
differences and composition. Group the terms of each polynomial equation
in the resulting outputs by total degree. All but finitely many solutions
must annihilate every homogeneous part separately. One nonzero solution
of those separated equations gives a dense set of rational solutions.

Three constructions encode integer polynomial solvability as density.
The last uses only 3 and 5 with at most four nested derivatives for
up to fifteen variables. No undecidability theorem is assumed.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.HigherOperators

open Finset

/-- Evaluation of a homogeneous polynomial of degree k in operator outputs.
The identity is a scalar map, so x can also occur among the variables. -/
inductive HomOn (S : Set ℕ) : ℕ → (ℚ → ℚ) → Prop where
  | zero (k : ℕ) : HomOn S k (fun _ => 0)
  | const (a : ℚ) : HomOn S 0 (fun _ => a)
  | op {f} : BuiltOn S f → HomOn S 1 f
  | add {k f g} : HomOn S k f → HomOn S k g → HomOn S k (fun x => f x + g x)
  | mul {j k f g} : HomOn S j f → HomOn S k g → HomOn S (j+k) (fun x => f x * g x)

abbrev Hom := HomOn Set.univ

open ArithmeticDerivative.PartialQ NumberTheory NumberTheory.RationalHeight

variable {x : ℚ} {s : Finset ℕ}

private theorem outside_dvd {s : Finset ℕ} {f : ℕ → ℤ} {n : ℕ} {p : ℤ}
    (h : ∑ i ∈ s, f i = 0) (hn : n ∈ s)
    (hd : ∀ i ∈ s, i ≠ n → p ∣ f i) : p ∣ f n := by
  have he : p ∣ ∑ i ∈ s.erase n, f i :=
    Finset.dvd_sum fun i hi => hd _ (mem_erase.mp hi).2 (mem_erase.mp hi).1
  simpa only [sum_erase_eq_sub hn,h,zero_sub,dvd_neg] using he

/-- Clear the denominators after removing the lowest power.
The numerator divides the bottom coefficient, the denominator divides the top one. -/
private theorem small_root (hx : x ≠ 0) {z : ℕ → ℤ} {B : ℕ} (hs : s.Nonempty)
    (hb : ∀ i ∈ s, z i ≠ 0 ∧ (z i).natAbs ≤ B)
    (he : ∑ i ∈ s, (z i : ℚ) * x^i = 0) : height x ≤ B := by
  let l := s.min' hs
  let u := s.max' hs
  have hl : l ∈ s := min'_mem s hs
  have hu : u ∈ s := max'_mem s hs
  have hlo : ∀ i ∈ s, l ≤ i := fun _ h => min'_le _ _ h
  have hhi : ∀ i ∈ s, i ≤ u := fun _ h => le_max' _ _ h
  let t (i : ℕ) : ℤ := z i * x.num^(i-l) * (x.den:ℤ)^(u-i)
  have hs' : ∑ i ∈ s, t i = 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sum,Int.cast_zero]
    apply mul_left_cancel₀ (pow_ne_zero l hx)
    rw [mul_zero,← mul_zero ((x.den:ℚ)^(u-l)),← he,mul_sum,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have h₁ := hlo i hi
    have h₂ := hhi i hi
    dsimp [t]
    push_cast
    rw [← x.mul_den_eq_num,mul_pow]
    calc
      _ = (x.den:ℚ)^((i-l)+(u-i)) * ((z i:ℚ)*x^(l+(i-l))) := by rw [pow_add,pow_add]; ring
      _ = _ := by rw [Nat.add_sub_of_le h₁,show i-l+(u-i) = u-l by omega]
  rw [height_iff]
  constructor
  · have hd : x.num ∣ t l := outside_dvd hs' hl fun i hi hne => by
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_pow_self _ (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (hlo i hi) hne.symm))) _) _
    have h : x.num.natAbs ∣ (z l).natAbs*x.den^(u-l) := by
      simpa [t,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hd
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (hb _ hl).1)
      ((x.reduced.pow_right _).dvd_of_dvd_mul_right h)).trans (hb _ hl).2
  · have hd : (x.den:ℤ) ∣ t u := outside_dvd hs' hu fun i hi hne =>
      dvd_mul_of_dvd_right
        (dvd_pow_self _ (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (hhi i hi) hne))) _
    have h : x.den ∣ (z u).natAbs * x.num.natAbs^(u-l) := by
      simpa [t,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hd
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (hb _ hu).1)
      ((x.reduced.symm.pow_right _).dvd_of_dvd_mul_right h)).trans (hb _ hu).2

private structure Bound (k : ℕ) (f : ℚ → ℚ) (m C d : ℕ) (S : Finset ℕ) : Prop where
  size : ∀ x, ∃ z : ℤ, (m:ℚ) * f x = (z:ℚ)*x^k ∧ z.natAbs ≤ C * (bits x)^d
  scale : ∀ c, Off S c → ∀ x, f (c*x) = c^k * f x

private theorem control {P : Set ℕ} {k : ℕ} {f : ℚ → ℚ} (h : HomOn P k f) :
    ∃ (m C d : ℕ) (S : Finset ℕ), 0 < m ∧ PrimeSet S ∧ Bound k f m C d S := by
  induction h with
  | zero k =>
    exact ⟨1,0,0,∅,one_pos,by simp [PrimeSet],
      fun x => ⟨0,by simp⟩,fun c _ x => by simp⟩
  | const a =>
    refine ⟨a.den,a.num.natAbs,0,∅,a.den_pos,by simp [PrimeSet],fun x => ?_,fun c _ x => by simp⟩
    exact ⟨a.num,by simp [mul_comm,a.mul_den_eq_num]⟩
  | op h =>
    obtain ⟨F,rfl⟩ := asOp h
    refine ⟨F.den,F.coeff,F.degree,F.support,F.estimate.pos,F.primes,
      fun x => ?_,fun c hc x => by simpa using F.scale hc x⟩
    obtain ⟨z,hz,hs⟩ := F.estimate.bound x
    have hp := F.estimate.pos
    exact ⟨z,by rw [hz,pow_one]; field_simp,hs⟩
  | @add k f g _ _ h₁ h₂ =>
    obtain ⟨m,C,d,S,hm,hS,hf⟩ := h₁
    obtain ⟨n,D,e,T,hn,hT,hg⟩ := h₂
    refine ⟨m*n,C*n+D*m,max d e,S ∪ T,Nat.mul_pos hm hn,hS.union hT,fun x => ?_,?_⟩
    · obtain ⟨u,hu,hcu⟩ := hf.size x
      obtain ⟨v,hv,hcv⟩ := hg.size x
      refine ⟨u*n+v*m,?_,?_⟩
      · push_cast
        linear_combination (n:ℚ)*hu + (m:ℚ)*hv
      · apply (Int.natAbs_add_le ..).trans
        rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,add_mul]
        apply Nat.add_le_add
        · rw [mul_right_comm C]
          exact Nat.mul_le_mul_right _ (hcu.trans (Nat.mul_le_mul_left C
            (Nat.pow_le_pow_right (bits_pos _) (le_max_left ..))))
        · rw [mul_right_comm D]
          exact Nat.mul_le_mul_right _ (hcv.trans (Nat.mul_le_mul_left D
            (Nat.pow_le_pow_right (bits_pos _) (le_max_right ..))))
    · intro c hc x
      rw [hf.scale c (hc.mono subset_union_left),hg.scale c (hc.mono subset_union_right),mul_add]
  | @mul j k f g _ _ h₁ h₂ =>
    obtain ⟨m,C,d,S,hm,hS,hf⟩ := h₁
    obtain ⟨n,D,e,T,hn,hT,hg⟩ := h₂
    refine ⟨m*n,C*D,d+e,S ∪ T,Nat.mul_pos hm hn,hS.union hT,fun x => ?_,?_⟩
    · obtain ⟨u,hu,hcu⟩ := hf.size x
      obtain ⟨v,hv,hcv⟩ := hg.size x
      refine ⟨u*v,?_,?_⟩
      · push_cast
        rw [mul_mul_mul_comm (m:ℚ) _ (f x),hu,hv,pow_add]
        ring
      · rw [Int.natAbs_mul,pow_add,mul_mul_mul_comm C D]
        exact Nat.mul_le_mul hcu hcv
    · intro c hc x
      rw [hf.scale c (hc.mono subset_union_left),hg.scale c (hc.mono subset_union_right),pow_add]
      ring

private theorem Bound.extend {m C d C' d' k : ℕ} {S T : Finset ℕ} {f : ℚ → ℚ}
    (h : Bound k f m C d S) (n : ℕ) (hc : C*n ≤ C') (hd : d ≤ d') (hST : S ⊆ T) :
    Bound k f (m*n) C' d' T := by
  refine ⟨fun x => ?_,fun c h' => h.scale c (h'.mono hST)⟩
  obtain ⟨z,he,hz⟩ := h.size x
  refine ⟨z*n,?_,?_⟩
  · push_cast
    linear_combination (n:ℚ)*he
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    apply (Nat.mul_le_mul_right n hz).trans
    rw [mul_right_comm]
    exact Nat.mul_le_mul hc (Nat.pow_le_pow_right (bits_pos x) hd)

private theorem joint {ι : Type} (I : Finset ι) (k : ι → ℕ) (f : ι → ℚ → ℚ)
    (h : ∀ i ∈ I, Hom (k i) (f i)) :
    ∃ (m C d : ℕ) (S : Finset ℕ), 0 < m ∧ PrimeSet S ∧
      ∀ i ∈ I, Bound (k i) (f i) m C d S := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1,0,0,∅,one_pos,by simp [PrimeSet],by simp⟩
  | @insert i I _ ih =>
    obtain ⟨m,C,d,S,hm,hS,hf⟩ := control (h i (mem_insert_self ..))
    obtain ⟨n,D,e,T,hn,hT,hg⟩ := ih (fun _ hi => h _ (mem_insert_of_mem hi))
    refine ⟨m*n,C*n+D*m,max d e,S ∪ T,Nat.mul_pos hm hn,hS.union hT,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hf.extend n (Nat.le_add_right ..) (le_max_left ..) subset_union_left
    · rw [Nat.mul_comm m n]
      exact (hg j hj).extend m (Nat.le_add_left ..) (le_max_right ..) subset_union_right

private theorem estimate {C d m : ℕ} {f : ℕ → ℚ → ℚ}
    (hm : 0 < m) (hf : ∀ i ∈ s, ∀ x : ℚ, ∃ z : ℤ,
      (m:ℚ) * f i x = (z:ℚ)*x^i ∧ z.natAbs ≤ C * (bits x)^d)
    (hx : x ≠ 0) (he : ∑ i ∈ s, f i x = 0) (hne : ∃ i ∈ s, f i x ≠ 0) :
    height x ≤ C*(bits x)^d := by
  classical
  choose! z hz using fun i hi => hf i hi x
  let t := s.filter (fun i => f i x ≠ 0)
  obtain ⟨i,hi,hix⟩ := hne
  refine small_root hx (z:=z) (s:=t) ⟨i,mem_filter.mpr ⟨hi,hix⟩⟩ ?_ ?_
  · intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    refine ⟨?_,(hz j hj).2⟩
    intro hzero
    apply mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hj'
    rw [(hz j hj).1,hzero,Int.cast_zero,zero_mul]
  · calc
      _ = ∑ j ∈ t, (m:ℚ)*f j x :=
        sum_congr rfl fun j hj => (hz _ (mem_filter.mp hj).1).1.symm
      _ = 0 := by rw [← Finset.mul_sum,show ∑ j ∈ t, f j x = 0 by
                              simpa only [t,sum_filter_ne_zero] using he,mul_zero]

def Solutions (I J : Finset ℕ) (f : ℕ → ℕ → ℚ → ℚ) :=
  {x : ℚ | ∀ i ∈ I, ∑ j ∈ J, f i j x = 0}

def Separated (I J : Finset ℕ) (f : ℕ → ℕ → ℚ → ℚ) :=
  {x : ℚ | ∀ i ∈ I, ∀ j ∈ J, f i j x = 0}

/-- Integer polynomial expressions. Negative coefficients are allowed. -/
inductive Expr (k : ℕ) where
  | lit : ℤ → Expr k
  | var : Fin k → Expr k
  | add : Expr k → Expr k → Expr k
  | mul : Expr k → Expr k → Expr k

namespace Expr
variable {k : ℕ}

def value (z : Fin k → ℤ) : Expr k → ℤ
  | lit c => c
  | var i => z i
  | add f g => f.value z + g.value z
  | mul f g => f.value z * g.value z

def deg : Expr k → ℕ
  | lit _ => 0
  | var _ => 1
  | add f g => max f.deg g.deg
  | mul f g => f.deg + g.deg

/-- Homogenize with x and replace the i-th variable by pᵢ D_{pᵢ}(x). -/
def form (p : Fin k → ℕ) : Expr k → ℚ → ℚ
  | lit c, _ => c
  | var i, x => p i * partialD (p i) x
  | add f g, x => f.form p x * x ^ (max f.deg g.deg - f.deg) +
      g.form p x * x ^ (max f.deg g.deg - g.deg)
  | mul f g, x => f.form p x * g.form p x

/-- One extra factor of x makes zero a solution even for constant inputs. -/
def equation (p : Fin k → ℕ) (f : Expr k) (x : ℚ) : ℚ := f.form p x * x

end Expr

private theorem scalarId : Hom 1 (fun x => x) := by
  simpa only [one_mul] using HomOn.op (S := Set.univ) (BuiltOn.scalar (S := Set.univ) 1)

private theorem idPow (n : ℕ) : Hom n (fun x => x^n) := by
  induction n with
  | zero => simpa only [pow_zero] using HomOn.const (S := Set.univ) 1
  | succ n h => simpa only [pow_succ] using h.mul scalarId

private theorem formHom {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (f : Expr k) :
    Hom f.deg (f.form p) := by
  induction f with
  | lit c => exact HomOn.const (S := Set.univ) c
  | var i => exact (HomOn.const (S := Set.univ) (p i)).mul (HomOn.op (S := Set.univ) (.axis (p i) (hp i) (Set.mem_univ _)))
  | add f g h j =>
    have a := h.mul (idPow (max f.deg g.deg - f.deg))
    have b := j.mul (idPow (max f.deg g.deg - g.deg))
    rw [Nat.add_sub_of_le (le_max_left ..)] at a
    rw [Nat.add_sub_of_le (le_max_right ..)] at b
    exact a.add b
  | mul f g h j => exact h.mul j

private theorem evalForm {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (f : Expr k)
    (x : ℚ) : f.form p x = (f.value (fun i => padicValRat (p i) x) : ℚ)*x^f.deg := by
  induction f with
  | lit c => simp [Expr.value,Expr.form,Expr.deg]
  | var i =>
    have hn : (p i:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp i).ne_zero
    change (p i:ℚ) * dp (p i) x = (padicValRat (p i) x:ℚ) * x^1
    rw [dp_eq (hp i),mul_div_cancel₀ _ hn,pow_one,mul_comm]
  | add f g a b =>
    rw [Expr.form,a,b,mul_assoc,mul_assoc _ (x^g.deg),← pow_add,← pow_add,
      Nat.add_sub_of_le (le_max_left ..),Nat.add_sub_of_le (le_max_right ..),
      Expr.value,Int.cast_add,Expr.deg,add_mul]
  | mul f g a b =>
    rw [Expr.form,a,b,Expr.value,Int.cast_mul,Expr.deg,pow_add,mul_mul_mul_comm]

private theorem prescribe {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime)
    (hi : Function.Injective p) (z : Fin k → ℤ) :
    ∃ x : ℚ, x ≠ 0 ∧ ∀ i, padicValRat (p i) x = z i := by
  have h (s : Finset (Fin k)) :
      ∃ x : ℚ, x ≠ 0 ∧ ∀ i ∈ s, padicValRat (p i) x = z i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_ne_zero,by simp⟩
    | @insert j s hj ih =>
      obtain ⟨x,hx,v⟩ := ih
      let e := z j - padicValRat (p j) x
      have hn : (p j : ℚ)^e ≠ 0 :=
        zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hp j).ne_zero)
      refine ⟨_,mul_ne_zero hx hn,?_⟩
      intro i hmem
      have : Fact (p i).Prime := ⟨hp i⟩
      rw [padicValRat.mul hx hn,padicValRat.zpow]
      rcases mem_insert.mp hmem with rfl | hmem
      · rw [padicValRat.self (hp _).one_lt,mul_one]
        unfold e
        omega
      · have he : p i ≠ p j := fun h => hj (hi h ▸ hmem)
        rw [padicValRat.of_nat,← Nat.factorization_def _ (hp i),(hp j).factorization,
          Finsupp.single_eq_of_ne he,Nat.cast_zero,mul_zero,add_zero,v i hmem]
  simpa using h univ

/-- A height cutoff given common denominator and coefficient bounds. -/
theorem exceptionalHeight {I J : Finset ℕ} {f : ℕ → ℕ → ℚ → ℚ} {m C d : ℕ}
    (hm : 0 < m)
    (hf : ∀ i ∈ I, ∀ j ∈ J, ∀ x : ℚ, ∃ z : ℤ,
      (m:ℚ) * f i j x = (z:ℚ)*x^j ∧ z.natAbs ≤ C * (bits x)^d)
    {x : ℚ} (hx0 : x ≠ 0) (hx : x ∈ Solutions I J f \ Separated I J f) :
    height x ≤ cutoff C d := by
  have hg : ¬(∀ i ∈ I, ∀ j ∈ J, f i j x = 0) := hx.2
  push Not at hg
  obtain ⟨i,hi,hne⟩ := hg
  exact height_cutoff_refined (estimate hm (hf i hi) hx0 (hx.1 i hi) hne)

/-- Only finitely many solutions require cancellation between degrees. -/
theorem exceptionalFinite (I J : Finset ℕ) (f : ℕ → ℕ → ℚ → ℚ)
    (hf : ∀ i ∈ I, ∀ j ∈ J, Hom j (f i j)) :
    (Solutions I J f \ Separated I J f).Finite := by
  obtain ⟨m,C,d,S,hm,_,h⟩ := joint (I ×ˢ J) Prod.snd (fun t => f t.1 t.2)
    (fun _ ht => hf _ (mem_product.mp ht).1 _ (mem_product.mp ht).2)
  refine ((Set.finite_singleton (0:ℚ)).union (height_finite (cutoff C d))).subset ?_
  intro x hx
  by_cases hx0 : x = 0
  · exact .inl hx0
  exact .inr (exceptionalHeight (m := m) (C := C) (d := d) hm
    (fun i hi j hj => (h (i,j) (mem_product.mpr ⟨hi,hj⟩)).size) hx0 hx)

/-- The solution set is dense precisely when the separated equations have
a nonzero solution. Otherwise it is finite. -/
theorem classification (I J : Finset ℕ) (f : ℕ → ℕ → ℚ → ℚ)
    (hf : ∀ i ∈ I, ∀ j ∈ J, Hom j (f i j)) :
    (Dense (Solutions I J f) ↔ ∃ x : ℚ, x ≠ 0 ∧ x ∈ Separated I J f) ∧
    ((Solutions I J f).Finite ∨ Dense (Solutions I J f)) := by
  by_cases he : ∃ x : ℚ, x ≠ 0 ∧ x ∈ Separated I J f
  · suffices hd : Dense (Solutions I J f) from ⟨iff_of_true hd he,.inr hd⟩
    obtain ⟨x,hx0,hx⟩ := he
    obtain ⟨m,C,d,S,_,hS,h⟩ := joint (I ×ˢ J) Prod.snd (fun t => f t.1 t.2)
      (fun _ ht => hf _ (mem_product.mp ht).1 _ (mem_product.mp ht).2)
    apply dense_of_off (P := fun y => y ∈ Solutions I J f) hS hx0
    intro c hc i hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [(h (i,j) (mem_product.mpr ⟨hi,hj⟩)).scale c hc x, hx i hi j hj, mul_zero]
  · have hfin : (Solutions I J f).Finite := by
      refine ((exceptionalFinite I J f hf).union (Set.finite_singleton 0)).subset ?_
      intro x hx
      by_cases hx0 : x = 0
      · exact .inr hx0
      exact .inl ⟨hx,fun ha => he ⟨x,hx0,ha⟩⟩
    exact ⟨iff_of_false (fun hd => hd.infinite hfin) he,.inl hfin⟩

theorem homogeneousTest {P : Set ℕ} {k j : ℕ} (f : Expr k) {F : ℚ → ℚ}
    (h : HomOn P j F) (h₀ : F 0 = 0) (data : ℚ → Fin k → ℤ)
    (hall : ∀ z : Fin k → ℤ, ∃ x : ℚ, x ≠ 0 ∧ ∀ i, data x i = z i)
    (test : ∀ x : ℚ, x ≠ 0 → (F x = 0 ↔ f.value (data x) = 0)) :
    (Dense {x : ℚ | F x = 0} ↔ ∃ z : Fin k → ℤ, f.value z = 0) ∧
    ({x : ℚ | F x = 0} = {0} ↔ ¬∃ z : Fin k → ℤ, f.value z = 0) := by
  by_cases he : ∃ z : Fin k → ℤ, f.value z = 0
  · obtain ⟨z,hz⟩ := he
    obtain ⟨x,hx,hz'⟩ := hall z
    have hzero := (test x hx).mpr (by rw [funext hz',hz])
    obtain ⟨_,_,_,_,_,hS,hf⟩ := control h
    have hd : Dense {y : ℚ | F y = 0} := by
      apply dense_of_off hS hx
      intro c hc
      rw [hf.scale c hc,hzero,mul_zero]
    have hn : {y : ℚ | F y = 0} ≠ ({0} : Set ℚ) := by
      intro hset
      have hh : x ∈ {y : ℚ | F y = 0} := hzero
      rw [hset] at hh
      exact hx hh
    exact ⟨iff_of_true hd ⟨z,hz⟩,iff_of_false hn (not_not.mpr ⟨z,hz⟩)⟩
  · have hset : {y : ℚ | F y = 0} = ({0} : Set ℚ) := by
      ext x
      simp only [Set.mem_ofPred,Set.mem_singleton_iff]
      by_cases hx : x = 0
      · simp [hx,h₀]
      exact iff_of_false (fun hy => he ⟨_,(test x hx).mp hy⟩) hx
    have hfin : Set.Finite {y : ℚ | F y = 0} := hset ▸ Set.finite_singleton _
    exact ⟨iff_of_false (fun hd => hd.infinite hfin) he,iff_of_true hset he⟩

/-- An integer polynomial has an integral zero exactly when its associated
first-order homogeneous equation is dense. Otherwise the sole solution is 0.
This is the reduction itself, with no undecidability theorem as a premise. -/
theorem integerTest {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime)
    (hi : Function.Injective p) (f : Expr k) :
    Hom (f.deg + 1) (f.equation p) ∧
    (Dense {x : ℚ | f.equation p x = 0} ↔ ∃ z : Fin k → ℤ, f.value z = 0) ∧
    ({x : ℚ | f.equation p x = 0} = {0} ↔ ¬∃ z : Fin k → ℤ, f.value z = 0) := by
  have h : Hom (f.deg + 1) (f.equation p) := (formHom p hp f).mul scalarId
  refine ⟨h,?_⟩
  apply homogeneousTest f h (by simp [Expr.equation]) (fun x i => padicValRat (p i) x)
    (prescribe p hp hi)
  intro x hx
  rw [Expr.equation,evalForm p hp]
  simp [mul_eq_zero,hx,pow_ne_zero _ hx]

/-- Iterate the same first-order operator, using only the prime 3. -/
def walk (i : ℕ) : ℚ → ℚ :=
  (fun x : ℚ => x + 6*partialD 3 x)^[i]

/-- A pair of homogeneous expressions representing a ratio. All operations
below use polynomial expressions alone. -/
structure Pair where
  num : ℚ → ℚ
  den : ℚ → ℚ

namespace Pair

def lit (a : ℤ) : Pair := ⟨fun _ => a, fun _ => 1⟩

def add (a b : Pair) : Pair where
  num x := a.num x * b.den x + b.num x * a.den x
  den x := a.den x * b.den x

def mul (a b : Pair) : Pair where
  num x := a.num x * b.num x
  den x := a.den x * b.den x

def readAt (i : ℕ) : Pair := ⟨fun x => 5 * partialD 5 (walk i x), walk i⟩

/-- Consecutive increments of the 5-adic valuation are nonnegative.
Their difference can represent an arbitrary integer. -/
def digit (i : ℕ) : Pair :=
  ((lit 2).mul (readAt (2*i+1))).add
    ((lit (-1)).mul ((readAt (2*i)).add (readAt (2*i+2))))

end Pair

def Expr.encode {k : ℕ} : Expr k → Pair
  | lit a => Pair.lit a
  | var i => Pair.digit i
  | add f g => f.encode.add g.encode
  | mul f g => f.encode.mul g.encode

/-- Degree of both entries of the encoded pair before multiplying by x. -/
def Expr.encodingDegree {k : ℕ} : Expr k → ℕ
  | lit _ => 0
  | var _ => 3
  | add f g | mul f g => f.encodingDegree + g.encodingDegree

def Expr.atTwoPrimes {k : ℕ} (f : Expr k) (x : ℚ) : ℚ := f.encode.num x * x

private theorem three : Nat.Prime 3 := by decide
private theorem five : Nat.Prime 5 := by decide

private theorem readPower {p t e K : ℕ} (hp : p.Prime) (he : e < K)
    (h : t ≡ p^e [MOD p^K]) : 0 < t ∧ t.factorization p = e := by
  have hn : ¬p^K ∣ t := by
    rw [h.dvd_iff (dvd_refl _),Nat.pow_dvd_pow_iff_le_right hp.one_lt]
    omega
  have ht : t ≠ 0 := fun heq => hn (heq ▸ dvd_zero _)
  have hi : p^e ∣ t := (h.dvd_iff (pow_dvd_pow p he.le)).mpr (dvd_refl _)
  have hl := (hp.pow_dvd_iff_le_factorization ht).mp hi
  have hu := mt (hp.pow_dvd_iff_le_factorization ht).mpr hn
  refine ⟨Nat.pos_of_ne_zero ht,le_antisymm ?_ hl⟩
  by_contra! ha
  have hb := (hp.pow_dvd_iff_le_factorization ht).mpr ha
  rw [h.dvd_iff (pow_dvd_pow p he),Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hb
  omega

private theorem steer (K e a b : ℕ) (ha : a ≤ 5^K) :
    ∃ m : ℕ, 0 < m ∧ m.factorization 3 = e ∧ a + 2*m ≡ b [MOD 5^K] := by
  obtain ⟨u,hu,hv⟩ := Nat.chineseRemainder ((show Nat.Coprime 2 5 by decide).pow_right K)
    0 (b + 5^K - a)
  obtain ⟨w,hw⟩ := Nat.modEq_zero_iff_dvd.mp hu
  obtain ⟨m,h₃,h₅⟩ := Nat.chineseRemainder
    (((show Nat.Coprime 3 5 by decide).pow_left (e+1)).pow_right K) (3^e) w
  obtain ⟨hm,hf⟩ := readPower three (Nat.lt_succ_self e) h₃
  refine ⟨m,hm,hf,((h₅.mul_left 2).add_left a).trans ?_⟩
  rw [← hw]
  apply (hv.add_left a).trans
  rw [Nat.add_sub_of_le (show a ≤ b + 5^K by omega)]
  exact (Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl b)).symm

private theorem jump {t m : ℕ} (ht : 0 < t) (hm : 0 < m)
    (hv : t.factorization 3 = m) :
    (t+2*m).factorization 3 = m.factorization 3 := by
  have he : (2*m).factorization 3 = m.factorization 3 := by
    rw [Nat.factorization_mul (by decide) hm.ne']
    change (2:ℕ).factorization 3 + m.factorization 3 = _
    rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3:ℕ) ∣ 2),zero_add]
  have h : (2*m).factorization 3 < t.factorization 3 := by
    rw [he,hv]
    exact Nat.factorization_lt 3 hm.ne'
  have hh (j : ℕ) (hj : j ≤ t.factorization 3) :
      j ≤ (t+2*m).factorization 3 ↔ j ≤ (2*m).factorization 3 := by
    rw [← three.pow_dvd_iff_le_factorization (by omega : t+2*m ≠ 0),
      ← three.pow_dvd_iff_le_factorization (by omega : 2*m ≠ 0),
      Nat.dvd_add_right ((three.pow_dvd_iff_le_factorization ht.ne').mpr hj)]
  have := hh _ (Nat.succ_le_of_lt h)
  have := (hh _ h.le).mpr le_rfl
  omega

private def track (t : ℕ) := t + 2*t.factorization 3

/-- Prescribe the 5-adic readings backwards. The choice of the next
3-adic order leaves a free residue class modulo every power of 5. -/
private theorem arrange (n K : ℕ) (d : ℕ → ℕ) (hd : ∀ i < n, d i < K) :
    ∃ e : ℕ, ∀ t : ℕ, t.factorization 3 = e → t ≡ 5^(d 0) [MOD 5^K] →
      ∀ i < n, (track^[i] t).factorization 5 = d i := by
  induction n generalizing d with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨e,ih⟩ := ih (fun i => d (i+1)) (fun i hi => hd (i+1) (by omega))
    have hl := hd 0 (by omega)
    obtain ⟨m,hm,h₃,h₅⟩ := steer K e (5^(d 0)) (5^(d 1)) (Nat.pow_le_pow_right (by decide) hl.le)
    refine ⟨m,?_⟩
    intro t ht h i hi
    obtain ⟨hp,hf⟩ := readPower five hl h
    cases i with
    | zero => exact hf
    | succ i =>
      rw [Function.iterate_succ_apply]
      apply ih _ _ _ i (by omega)
      · simpa only [track,ht,h₃] using (jump hp hm ht).trans h₃
      · rw [track,ht]
        exact (h.add_right _).trans h₅

private theorem samples (n : ℕ) (d : ℕ → ℕ) :
    ∃ z : ℕ, ∀ i < n, (track^[i] (2*z+1)).factorization 5 = d i := by
  let K := (range n).sup d + 1
  have h (i : ℕ) (hi : i < n) : d i < K :=
    Nat.lt_succ_of_le (le_sup (mem_range.mpr hi))
  obtain ⟨e,he⟩ := arrange n K d h
  obtain ⟨t,h₃,h₅⟩ := Nat.chineseRemainder
    (((show Nat.Coprime 3 2 by decide).mul_right
      ((show Nat.Coprime 3 5 by decide).pow_right K)).pow_left (e+1)) (3^e) (5^(d 0))
  have ho : t ≡ 1 [MOD 2] :=
    (h₅.of_dvd (dvd_mul_right ..)).trans
      (by simpa using (show 5 ≡ 1 [MOD 2] by decide).pow (d 0))
  obtain ⟨z,hz⟩ : Odd t := Nat.odd_iff.mpr ho
  exact ⟨z,hz ▸ he t (readPower three (Nat.lt_succ_self e) h₃).2 (h₅.of_dvd (dvd_mul_left ..))⟩

private theorem walkBuilt (i : ℕ) : BuiltOn {3, 5} (walk i) := by
  have h : BuiltOn {3, 5} (fun x => x + 6*partialD 3 x) := by
    have a : BuiltOn {3, 5} (fun x => x) := by
      simpa only [one_mul] using BuiltOn.scalar (S := ({3, 5} : Set ℕ)) 1
    exact a.add ((BuiltOn.scalar (S := ({3, 5} : Set ℕ)) 6).comp (.axis 3 three (by simp)))
  induction i with
  | zero =>
    change BuiltOn {3, 5} (fun x => x)
    simpa only [one_mul] using BuiltOn.scalar (S := ({3, 5} : Set ℕ)) 1
  | succ i ih =>
    unfold walk
    rw [Function.iterate_succ']
    exact h.comp ih

private theorem walk_step (x : ℚ) (i : ℕ) :
    walk (i+1) x = walk i x * (↑(2 * padicValRat 3 (walk i x) + 1 : ℤ) : ℚ) := by
  unfold walk
  rw [Function.iterate_succ_apply']
  change _ + 6*dp 3 _ = _
  rw [dp_eq three]
  push_cast
  ring

private theorem walk_ne {x : ℚ} (hx : x ≠ 0) (i : ℕ) : walk i x ≠ 0 := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [walk_step]
    exact mul_ne_zero ih (Int.cast_ne_zero.mpr (by omega))

/-- The multiplier at time i is an iterate of t ↦ t + 2v₃(t). -/
private theorem multiplier (z i : ℕ) :
    walk (i+1) ((3:ℚ)^z) = walk i ((3:ℚ)^z) * (track^[i] (2*z+1) : ℕ) := by
  have ht (j : ℕ) : 0 < track^[j] (2*z+1) := by
    induction j with
    | zero => exact Nat.succ_pos _
    | succ j ih => rw [Function.iterate_succ_apply',track]; omega
  have h (j : ℕ) : 2 * padicValRat 3 (walk j ((3:ℚ)^z)) + 1 = (track^[j] (2*z+1) : ℕ) := by
    have : Fact (Nat.Prime 3) := ⟨three⟩
    induction j with
    | zero =>
      change 2 * padicValRat 3 ((↑(3:ℕ):ℚ)^z) + 1 = (↑(2*z+1 : ℕ):ℤ)
      rw [padicValRat.pow,padicValRat.self three.one_lt]
      push_cast
      ring
    | succ j ih =>
      rw [walk_step,ih,Int.cast_natCast,
        padicValRat.mul (walk_ne (by positivity) j) (Nat.cast_ne_zero.mpr (ht j).ne'),
        padicValRat.of_nat,← Nat.factorization_def _ three,Function.iterate_succ_apply',track]
      push_cast
      linarith
  rw [walk_step,h,Int.cast_natCast]

private def scan (x : ℚ) (i : ℕ) : ℤ := padicValRat 5 (walk i x)

private theorem record (n : ℕ) (d : ℕ → ℕ) :
    ∃ x : ℚ, x ≠ 0 ∧ ∀ i < n, scan x (i+1) = scan x i + (d i : ℤ) := by
  obtain ⟨z,hz⟩ := samples n d
  refine ⟨(3:ℚ)^z,by positivity,?_⟩
  intro i hi
  have : Fact (Nat.Prime 5) := ⟨five⟩
  have hn : 0 < track^[i] (2*z+1) := by
    induction i with
    | zero => exact Nat.succ_pos _
    | succ i ih =>
      rw [Function.iterate_succ_apply',track]
      exact Nat.add_pos_left (ih (by omega)) _
  rw [scan,scan,multiplier,padicValRat.mul (walk_ne (by positivity) i)
    (Nat.cast_ne_zero.mpr hn.ne'),padicValRat.of_nat,← Nat.factorization_def _ five,hz i hi]

private def dataAt (x : ℚ) (i : ℕ) : ℤ :=
  2 * scan x (2*i+1) - scan x (2*i) - scan x (2*i+2)

/-- Two successive increments encode the positive and negative parts. -/
private theorem allData {k : ℕ} (z : Fin k → ℤ) :
    ∃ x : ℚ, x ≠ 0 ∧ ∀ i : Fin k, dataAt x i = z i := by
  let u (i : ℕ) := if h : i < k then z ⟨i,h⟩ else 0
  let d (i : ℕ) := if i % 2 = 0 then (u (i/2)).toNat else (-u (i/2)).toNat
  obtain ⟨x,hx,h⟩ := record (2*k) d
  refine ⟨x,hx,fun i => ?_⟩
  have h₁ := h (2*i.val) (by omega)
  have h₂ := h (2*i.val+1) (by omega)
  have ha : d (2*i.val) = (z i).toNat := by
    simp [d,u,show 2*i.val / 2 = i.val by omega,i.isLt]
  have hb : d (2*i.val+1) = (-z i).toNat := by
    simp [d,u,show (2*i.val+1) / 2 = i.val by omega,i.isLt]
  rw [ha] at h₁
  rw [hb,show 2*i.val+1+1=2*i.val+2 by omega] at h₂
  unfold dataAt
  omega

namespace Pair

/-- Clearing denominators uses the same degree rules with or without
a bound on the nesting of derivatives. -/
structure Grading where
  form : ℕ → (ℚ → ℚ) → Prop
  const (a : ℚ) : form 0 (fun _ => a)
  add {j f g} : form j f → form j g → form j (fun x => f x + g x)
  mul {i j f g} : form i f → form j g → form (i+j) (fun x => f x * g x)

def Correct (G : Grading) (j : ℕ) (a : Pair) (z : ℚ → ℤ) : Prop :=
  G.form j a.num ∧ G.form j a.den ∧ ∀ x : ℚ, x ≠ 0 →
    a.den x ≠ 0 ∧ a.num x = (z x:ℚ) * a.den x

theorem correctLit (G : Grading) (a : ℤ) : Correct G 0 (Pair.lit a) (fun _ => a) :=
  ⟨G.const a,G.const 1,fun _ _ => ⟨one_ne_zero,(mul_one _).symm⟩⟩

variable {G : Grading}

theorem Correct.plus {j k : ℕ} {a b : Pair} {u v : ℚ → ℤ}
    (ha : Correct G j a u) (hb : Correct G k b v) :
    Correct G (j+k) (a.add b) (fun x => u x + v x) := by
  obtain ⟨hj,gj,aj⟩ := ha
  obtain ⟨hk,gk,bk⟩ := hb
  have h := G.mul hk gj
  rw [add_comm] at h
  refine ⟨G.add (G.mul hj gk) h,G.mul gj gk,?_⟩
  intro x hx
  obtain ⟨ha,he⟩ := aj x hx
  obtain ⟨hb,hf⟩ := bk x hx
  refine ⟨mul_ne_zero ha hb,?_⟩
  simp only [Pair.add,he,hf,Int.cast_add]
  ring

theorem Correct.times {j k : ℕ} {a b : Pair} {u v : ℚ → ℤ}
    (ha : Correct G j a u) (hb : Correct G k b v) :
    Correct G (j+k) (a.mul b) (fun x => u x * v x) := by
  obtain ⟨hj,gj,aj⟩ := ha
  obtain ⟨hk,gk,bk⟩ := hb
  refine ⟨G.mul hj hk,G.mul gj gk,?_⟩
  intro x hx
  obtain ⟨ha,he⟩ := aj x hx
  obtain ⟨hb,hf⟩ := bk x hx
  refine ⟨mul_ne_zero ha hb,?_⟩
  simp only [Pair.mul,he,hf,Int.cast_mul]
  ring

end Pair

private def grading : Pair.Grading :=
  ⟨(HomOn {3, 5}), HomOn.const, HomOn.add, HomOn.mul⟩

private abbrev Correct := Pair.Correct grading

private theorem correctRead (i : ℕ) : Correct 1 (Pair.readAt i) (fun x => scan x i) := by
  have h5 : BuiltOn {3, 5} (partialD 5) := .axis 5 five (by simp)
  refine ⟨(HomOn.const 5).mul (.op (h5.comp (walkBuilt i))),
    .op (walkBuilt i),fun x hx => ⟨walk_ne hx i,?_⟩⟩
  change 5 * dp 5 (walk i x) = ((padicValRat 5 (walk i x) : ℤ) : ℚ) * walk i x
  rw [dp_eq five]
  push_cast
  ring

private theorem correctDigit (i : ℕ) : Correct 3 (Pair.digit i) (fun x => dataAt x i) := by
  have he : (fun x => dataAt x i) =
      (fun x => 2*scan x (2*i+1) + (-1)*(scan x (2*i) + scan x (2*i+2))) := by
    funext x
    unfold dataAt
    ring
  rw [he]
  exact ((Pair.correctLit grading 2).times (correctRead _)).plus
    ((Pair.correctLit grading (-1)).times ((correctRead _).plus (correctRead _)))

private theorem correctExpr {k : ℕ} (f : Expr k) :
    Correct f.encodingDegree f.encode (fun x => f.value (fun i => dataAt x i)) := by
  induction f with
  | lit a => exact Pair.correctLit grading a
  | var i => exact correctDigit i
  | add f g a b => exact a.plus b
  | mul f g a b => exact a.times b

/-- Two fixed primes suffice if the order may grow with the input.
The construction uses only linear combinations, products, D₃ and D₅. -/
theorem twoPrimeTest {k : ℕ} (f : Expr k) :
    HomOn {3, 5} (f.encodingDegree + 1) f.atTwoPrimes ∧
    (Dense {x : ℚ | f.atTwoPrimes x = 0} ↔ ∃ z : Fin k → ℤ, f.value z = 0) ∧
    ({x : ℚ | f.atTwoPrimes x = 0} = {0} ↔ ¬∃ z : Fin k → ℤ, f.value z = 0) := by
  obtain ⟨hj,_,h⟩ := correctExpr f
  have id3 : HomOn {3, 5} 1 (fun x => x) := by
    simpa only [one_mul] using HomOn.op (BuiltOn.scalar (S := ({3, 5} : Set ℕ)) 1)
  have hh : HomOn {3, 5} (f.encodingDegree + 1) f.atTwoPrimes := hj.mul id3
  refine ⟨hh,?_⟩
  apply homogeneousTest f hh (by simp [Expr.atTwoPrimes]) (fun x i => dataAt x i)
    (fun z => allData z)
  intro x hx
  obtain ⟨hd,he⟩ := h x hx
  rw [Expr.atTwoPrimes,he]
  simp [mul_eq_zero,hx,hd]

end ArithmeticDerivative.HigherOperators

/-!
# Sixteen independent readings at derivative depth four

A branch takes the step y ↦ y + 2p Dₚ(y) for p = 3 or 5. A fourth
letter reads the change in valuation across the third step. We prescribe
the sixteen changes simultaneously by constructing the tree backwards.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.HigherOperators.Branching

open ArithmeticDerivative.PartialQ

def prime (p : Bool) : ℕ := if p then 5 else 3

private theorem hp (p : Bool) : (prime p).Prime := by cases p <;> decide

def step (p : Bool) (x : ℚ) := x + (2 * (prime p : ℚ)) * partialD (prime p) x

def v (p : Bool) (x : ℚ) := padicValRat (prime p) x
private def t (p : Bool) (x : ℚ) := ((2 * v p x + 1 : ℤ) : ℚ)

private theorem tn (p : Bool) (x : ℚ) : t p x ≠ 0 :=
  Int.cast_ne_zero.mpr (by omega)

private theorem factor (p : Bool) (x : ℚ) : step p x = x * t p x := by
  change x + (2 * (prime p : ℚ)) * dp (prime p) x = _
  rw [dp_eq (hp p)]
  unfold t v
  push_cast
  have hn : (prime p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp p).ne_zero
  field_simp
  ring

private theorem sn (p : Bool) {x : ℚ} (hx : x ≠ 0) : step p x ≠ 0 := by
  rw [factor]
  exact mul_ne_zero hx (tn _ _)

def inc (x : ℚ) (p q : Bool) := v q (step p x) - v q x

private theorem readInc {x : ℚ} (hx : x ≠ 0) (p q : Bool) :
    inc x p q = v q (t p x) := by
  have : Fact (prime q).Prime := ⟨hp q⟩
  rw [inc, factor, v, padicValRat.mul hx (tn _ _)]
  simp [v]

private def seed (f : Bool → ℕ) := 3 ^ f false * 5 ^ f true

private theorem seed_pos (f : Bool → ℕ) : 0 < seed f := by unfold seed; positivity

private theorem small (p : Bool) (n : ℕ) (hn : n.Prime) (hne : prime p ≠ n) :
    v p n = 0 := by
  rw [v, padicValRat.of_nat, ← Nat.factorization_def _ (hp p), hn.factorization,
    Finsupp.single_eq_of_ne hne, Nat.cast_zero]

private theorem seed_val (f : Bool → ℕ) (p : Bool) : v p (seed f) = f p := by
  have : Fact (prime p).Prime := ⟨hp p⟩
  unfold v seed
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, padicValRat.mul (by positivity) (by positivity),
    padicValRat.pow, padicValRat.pow]
  cases p
  · rw [show padicValRat (prime false) (↑(3:ℕ)) = 1 from padicValRat.self (hp false).one_lt,
      show padicValRat (prime false) (↑(5:ℕ)) = 0 from
      small false 5 (by decide) (by decide)]
    simp
  · rw [show padicValRat (prime true) (↑(5:ℕ)) = 1 from padicValRat.self (hp true).one_lt,
      show padicValRat (prime true) (↑(3:ℕ)) = 0 from
      small true 3 (by decide) (by decide)]
    simp

private def pack (B : ℕ) (f : Bool → ℕ) := 2^B * seed f

private theorem big (B : ℕ) (f : Bool → ℕ) : B < pack B f :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ (seed_pos f))

private theorem packed (B : ℕ) (f : Bool → ℕ) (r : Bool) :
    v r (2 * (pack B f : ℚ)) = f r := by
  have : Fact (prime r).Prime := ⟨hp r⟩
  have h2 : padicValRat (prime r) 2 = 0 := by
    simpa [v] using small r 2 (by decide) (by cases r <;> decide)
  have h := seed_pos f
  unfold pack v
  push_cast
  rw [padicValRat.mul (by norm_num) (by positivity), padicValRat.mul (by positivity)
    (by positivity), padicValRat.pow, h2, mul_zero, zero_add, zero_add]
  exact seed_val f r

private theorem root (a : Bool → Bool → ℕ) :
    ∃ x : ℚ, x ≠ 0 ∧ ∀ p q, inc x p q = a p q := by
  let u (p : Bool) := seed (a p) / 2
  refine ⟨seed u, Nat.cast_ne_zero.mpr (seed_pos _).ne', fun p q => ?_⟩
  have ho : Odd (seed (a p)) :=
    (Odd.pow (by decide : Odd (3:ℕ))).mul (Odd.pow (by decide : Odd (5:ℕ)))
  have he : t p (seed u) = (seed (a p) : ℚ) := by
    rw [t, seed_val, ← Int.cast_natCast (R := ℚ) (seed (a p))]
    congr 1
    rw [Nat.odd_iff] at ho
    unfold u
    omega
  rw [readInc (Nat.cast_ne_zero.mpr (seed_pos _).ne'), he, seed_val]

/-- The old multiplier has strictly higher valuation than the added term. -/
private theorem advance {x : ℚ} (hx : x ≠ 0) (p q r : Bool) (B : ℕ) (f : Bool → ℕ)
    (he : inc x p q = pack B f) (hlt : (f r : ℤ) < inc x q r) :
    inc (step p x) q r = f r := by
  have : Fact (prime r).Prime := ⟨hp r⟩
  have eq : t q (step p x) = 2 * (pack B f : ℚ) + t q x := by
    rw [← Int.cast_natCast (R := ℚ) (pack B f), ← he]
    unfold inc t
    push_cast
    ring
  have hn := tn q (step p x)
  have hb := big B f
  have hpos : 0 < pack B f := by omega
  rw [eq] at hn
  rw [readInc hx] at hlt
  rw [readInc (sn p hx), eq, v, padicValRat.add_eq_of_lt hn (by positivity) (tn q x)
    (by change v r _ < v r _; rw [packed]; exact hlt)]
  exact packed B f r

abbrev Leaf := Bool × Bool × Bool × Bool

def reading (x : ℚ) (w : Leaf) : ℤ :=
  inc (step w.2.1 (step w.1 x)) w.2.2.1 w.2.2.2

private def bound (f : Bool → ℕ) := max (f false) (f true)

private theorem below (f : Bool → ℕ) (p : Bool) : f p ≤ bound f := by
  cases p
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- All sixteen increments can be specified independently, including zeros. -/
theorem prescribe (a : Leaf → ℕ) :
    ∃ x : ℚ, x ≠ 0 ∧ ∀ w, reading x w = a w := by
  let b p r s := pack (bound fun q => a (p,q,r,s)) (fun i => a (p,r,s,i))
  let c r s := pack (bound fun p => b p r s) (b r s)
  obtain ⟨x,hx,hc⟩ := root c
  have hb (p q r : Bool) : inc (step p x) q r = b p q r := by
    apply advance hx p q r _ (b p q) (hc p q)
    rw [hc, Int.ofNat_lt]
    exact lt_of_le_of_lt (below (fun i => b i q r) p) (big _ _)
  refine ⟨x,hx,?_⟩
  rintro ⟨p,q,r,s⟩
  apply advance (sn p hx) q r s _ (fun i => a (p,q,r,i)) (hb p q r)
  rw [hb, Int.ofNat_lt]
  exact lt_of_le_of_lt (below (fun i => a (p,i,r,s)) q) (big _ _)

/-- Four binary digits, with the low bit first. -/
def address (i : Fin 16) : Leaf :=
  (i.val.testBit 0, i.val.testBit 1, i.val.testBit 2, i.val.testBit 3)

private theorem distinct : ∀ i j, address i = address j → i = j := by decide

variable {k : ℕ}

def slot (hk : k ≤ 15) (i : Fin (k+1)) := address ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hk)⟩

def data (hk : k ≤ 15) (x : ℚ) (i : Fin k) :=
  reading x (slot hk i.succ) - reading x (slot hk 0)

theorem allData (hk : k ≤ 15) (z : Fin k → ℤ) :
    ∃ x : ℚ, x ≠ 0 ∧ ∀ i, data hk x i = z i := by
  have hi : Function.Injective (slot hk) := by
    intro i j h
    exact Fin.ext (congrArg (@Fin.val 16) (distinct _ _ h))
  let B := Finset.univ.sup (fun i => (z i).natAbs)
  let f : Fin (k+1) → ℕ := Fin.cases B (fun i => (z i + B).toNat)
  obtain ⟨x,hx,h⟩ := prescribe (Function.extend (slot hk) f (fun _ => 0))
  refine ⟨x,hx,fun i => ?_⟩
  have hl : (z i).natAbs ≤ B := Finset.le_sup (f := fun j => (z j).natAbs) (Finset.mem_univ i)
  rw [data,h,h,hi.extend_apply,hi.extend_apply]
  simp only [f, Fin.cases_succ, Fin.cases_zero]
  omega

/-- Linear combinations cost no derivative depth. Each axis costs one. -/
inductive Op : ℕ → (ℚ → ℚ) → Prop where
  | ident {d} : Op d (fun x => x)
  | scale {d f} (c : ℚ) : Op d f → Op d (fun x => c * f x)
  | add {d f g} : Op d f → Op d g → Op d (fun x => f x + g x)
  | diff {d f} (p : Bool) : Op d f → Op (d+1) (fun x => partialD (prime p) (f x))

private theorem Op.built {d f} (h : Op d f) : BuiltOn {3,5} f := by
  induction h with
  | ident => simpa only [one_mul] using BuiltOn.scalar (S := ({3,5} : Set ℕ)) 1
  | scale c _ ih => exact (BuiltOn.scalar c).comp ih
  | add _ _ a b => exact a.add b
  | diff p _ ih => exact (BuiltOn.axis _ (hp p) (by cases p <;> simp [prime])).comp ih

private theorem Op.weaken {d f} (h : Op d f) : Op (d+1) f := by
  induction h with
  | ident => exact .ident
  | scale c _ ih => exact .scale c ih
  | add _ _ a b => exact a.add b
  | diff p _ ih => exact .diff p ih

private theorem Op.branch {d f} (h : Op d f) (p : Bool) :
    Op (d+1) (fun x => step p (f x)) :=
  h.weaken.add (.scale _ (.diff p h))

/-- Homogeneous forms of degree j in outputs of depth at most four. -/
inductive Form : ℕ → (ℚ → ℚ) → Prop where
  | const (a : ℚ) : Form 0 (fun _ => a)
  | op {f} : Op 4 f → Form 1 f
  | add {j f g} : Form j f → Form j g → Form j (fun x => f x + g x)
  | mul {i j f g} : Form i f → Form j g → Form (i+j) (fun x => f x * g x)

theorem Form.hom {j f} (h : Form j f) : HomOn {3,5} j f := by
  induction h with
  | const a => exact .const a
  | op a => exact .op a.built
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

def ratio (p : Bool) (f : ℚ → ℚ) : Pair :=
  ⟨fun x => (prime p : ℚ) * partialD (prime p) (f x), f⟩

def minus (a b : Pair) := a.add ((Pair.lit (-1)).mul b)

def leaf (w : Leaf) : Pair :=
  let y := fun x => step w.2.1 (step w.1 x)
  minus (ratio w.2.2.2 (fun x => step w.2.2.1 (y x))) (ratio w.2.2.2 y)

def encode (hk : k ≤ 15) : Expr k → Pair
  | .lit a => Pair.lit a
  | .var i => minus (leaf (slot hk i.succ)) (leaf (slot hk 0))
  | .add f g => (encode hk f).add (encode hk g)
  | .mul f g => (encode hk f).mul (encode hk g)

def degree : Expr k → ℕ
  | .lit _ => 0
  | .var _ => 4
  | .add f g | .mul f g => degree f + degree g

def equation (hk : k ≤ 15) (f : Expr k) (x : ℚ) := (encode hk f).num x * x

private def grading : Pair.Grading :=
  ⟨Form, Form.const, Form.add, Form.mul⟩

private abbrev Correct := Pair.Correct grading

private theorem correctMinus {i j : ℕ} {a b : Pair} {u w : ℚ → ℤ}
    (ha : Correct i a u) (hb : Correct j b w) :
    Correct (i+j) (minus a b) (fun x => u x - w x) := by
  simpa only [Branching.minus, zero_add, neg_one_mul, sub_eq_add_neg] using
    ha.plus ((Pair.correctLit grading (-1)).times hb)

private theorem correctRatio (p : Bool) {f : ℚ → ℚ} (h : Op 3 f)
    (hn : ∀ x, x ≠ 0 → f x ≠ 0) :
    Correct 1 (ratio p f) (fun x => v p (f x)) := by
  refine ⟨.op (.scale _ (.diff p h)), .op h.weaken, fun x hx => ⟨hn x hx,?_⟩⟩
  change (prime p : ℚ) * dp (prime p) (f x) = _
  rw [dp_eq (hp p)]
  unfold v
  have hp' : (prime p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp p).ne_zero
  field_simp
  exact mul_comm _ _

private theorem correctLeaf (w : Leaf) : Correct 2 (leaf w) (fun x => reading x w) := by
  obtain ⟨p,q,r,s⟩ := w
  have hy : Op 2 (fun x => step q (step p x)) := (Op.ident.branch p).branch q
  exact correctMinus (correctRatio s (hy.branch r) (fun _ hx => sn r (sn q (sn p hx))))
    (correctRatio s hy.weaken (fun _ hx => sn q (sn p hx)))

private theorem correctExpr (hk : k ≤ 15) (f : Expr k) :
    Correct (degree f) (encode hk f) (fun x => f.value (data hk x)) := by
  induction f with
  | lit a => exact Pair.correctLit grading a
  | var i => exact correctMinus (correctLeaf (slot hk i.succ)) (correctLeaf (slot hk 0))
  | add _ _ a b => exact a.plus b
  | mul _ _ a b => exact a.times b

/-- Up to fifteen integer variables, two fixed primes and at most four
nested derivatives. The final factor x ensures that zero is always a root. -/
theorem depthFourTest (hk : k ≤ 15) (f : Expr k) :
    Form (degree f + 1) (equation hk f) ∧
    (Dense {x : ℚ | equation hk f x = 0} ↔ ∃ z : Fin k → ℤ, f.value z = 0) ∧
    ({x : ℚ | equation hk f x = 0} = {0} ↔ ¬∃ z : Fin k → ℤ, f.value z = 0) := by
  obtain ⟨hj,_,h⟩ := correctExpr hk f
  have hh : Form (degree f + 1) (equation hk f) := hj.mul (.op .ident)
  refine ⟨hh,?_⟩
  apply homogeneousTest f hh.hom (by simp [equation]) (data hk) (allData hk)
  intro x hx
  obtain ⟨hd,he⟩ := h x hx
  rw [equation,he]
  simp [mul_eq_zero,hx,hd]

end ArithmeticDerivative.HigherOperators.Branching
