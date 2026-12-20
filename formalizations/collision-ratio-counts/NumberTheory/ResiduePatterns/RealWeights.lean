module

public import NumberTheory.ResiduePatterns.Law
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real coefficients in a marked residue pattern

Approximate the weight a by w/v after choosing the marked primes S.
For irrational a one can require v ≡ 1 modulo all of S while making
|v a - w| arbitrarily small. This leaves the separation test intact.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.ResiduePatterns

open Finset Filter Distribution

variable {f g : ℕ → ℝ} {a ε : ℝ} {c : ℤ}

/-- The denominator avoids every marked prime. -/
theorem weight_approximation (a : ℝ) :
    ∃ M : ℕ, ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, M < p) →
      ∀ ε : ℝ, 0 < ε → ∃ v w : ℤ, v ≠ 0 ∧ (∀ p ∈ S, ¬ (p:ℤ) ∣ v) ∧
        |(v:ℝ)*a-w| < ε := by
  by_cases ha : Irrational a
  · refine ⟨0,fun S hs _ ε he => ?_⟩
    let D := 2 * denominator S
    have hd : 0 < D := Nat.mul_pos (by decide) (denominator_pos hs)
    have h : Dense (↑(AddSubgroup.closure {(D:ℝ)*a,1}) : Set ℝ) :=
      dense_addSubgroupClosure_pair_iff.mpr (by rw [div_one]; exact ha.natCast_mul hd.ne')
    obtain ⟨x,hx,hm⟩ := Metric.dense_iff.mp h (-a) ε he
    obtain ⟨i,j,rfl⟩ := AddSubgroup.mem_closure_pair.mp hm
    let v := i * (D:ℤ) + 1
    have hv (p : ℕ) (hp : p.Prime) (hdp : p ∣ D) : ¬ (p:ℤ) ∣ v := by
      unfold v
      rw [Int.dvd_add_right (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdp) i),
        Int.natCast_dvd]
      exact hp.not_dvd_one
    have hn : v ≠ 0 := by
      intro h
      apply hv 2 Nat.prime_two (dvd_mul_right ..)
      rw [h]
      exact dvd_zero _
    refine ⟨v,-j,hn,fun p hp => hv p (hs p hp)
      (dvd_mul_of_dvd_right (dvd_prod_of_mem id hp) _),?_⟩
    rw [Metric.mem_ball,Real.dist_eq,zsmul_eq_mul,zsmul_eq_mul] at hx
    unfold v
    push_cast
    convert hx using 2
    ring
  obtain ⟨r,hr⟩ := not_not.mp ha
  refine ⟨r.den,fun S _ h ε he => ⟨r.den,r.num,by exact_mod_cast r.den_ne_zero,?_,?_⟩⟩
  · intro p hp hd
    exact (h p hp).not_ge (Nat.le_of_dvd r.den_pos (Int.natCast_dvd_natCast.mp hd))
  rw [← hr,Rat.cast_def,Int.cast_natCast,mul_div_cancel₀ _ (by positivity),sub_self,abs_zero]
  exact he

theorem Approx.mean_bound (hf : Approx f c) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (∑ n ∈ Ioc 0 N, |f n|) ≤ N*C := by
  obtain ⟨_,h⟩ := hf
  obtain ⟨d,hd,_,t,ht,hu⟩ := h ∅ (by simp) (by simp) 1 one_pos
  obtain ⟨B,hB⟩ := ((range d).image (fun i => |t i|)).bddAbove
  have h₁ (i : ℕ) : |t i| ≤ B := by
    obtain ⟨_,he,_⟩ := ht (i%d) i (Nat.mod_modEq ..)
    rw [sum_empty] at he
    rw [← sub_eq_zero.mp he]
    exact hB (mem_image_of_mem _ (mem_range.mpr (Nat.mod_lt i hd)))
  have hp := (abs_nonneg _).trans (h₁ 0)
  refine ⟨1+B,by positivity,fun N => ?_⟩
  have h₂ (i : ℕ) : |f i| ≤ |f i - t i| + B := by
    have he := abs_sub_le (f i) (t i) 0
    rw [sub_zero,sub_zero] at he
    exact he.trans (add_le_add_right (h₁ i) _)
  refine (sum_le_sum (s := Ioc 0 N) (fun i _ => h₂ i)).trans ?_
  rw [sum_add_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_add]
  exact add_le_add_left (hu N) _

/-- A real multiple of a function with vanishing marked coefficient
may be added to one with coefficient one. -/
theorem Approx.add_real (hf : Approx f 1) (hg : Approx g 0) (a : ℝ) :
    ScaledApprox (fun n => f n + a*g n) := by
  obtain ⟨M,hM⟩ := weight_approximation a
  obtain ⟨C,hC,h⟩ := hg.mean_bound
  obtain ⟨A,hA⟩ := hf.mul_uniform
  obtain ⟨B,hB⟩ := hg.mul_uniform
  refine ⟨max M (max A B),fun S hs hS ε he => ?_⟩
  simp only [max_lt_iff] at hS
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨v,w,hv,hc,hw⟩ := hM S hs (fun p hp => (hS p hp).1) _ (div_pos hδ hC)
  obtain ⟨d,hd,hp,t,ht,hu⟩ := hA S hs (fun p hp => (hS p hp).2.1) v _ hδ
  obtain ⟨e,h₀,hq,s,hs',hr⟩ := hB S hs (fun p hp => (hS p hp).2.2) w _ hδ
  have hj := ht.add hs'
  rw [mul_one,mul_zero,add_zero] at hj
  refine ⟨v,by exact_mod_cast Int.one_le_abs hv,v,hc,d*e,Nat.mul_pos hd h₀,
    fun p h₁ => (hp p h₁).mul_left (hq p h₁),_,hj,fun N => ?_⟩
  have hi (i : ℕ) :
      |(v:ℝ)*(f i + a*g i) - (t i + s i)| ≤
        |(v:ℝ)*f i - t i| + |(w:ℝ)*g i - s i| + |(v:ℝ)*a-w| * |g i| := by
    rw [show (v:ℝ)*(f i + a*g i) - (t i + s i) =
      ((v:ℝ)*f i - t i) + ((w:ℝ)*g i - s i) + ((v:ℝ)*a-w)*g i by ring,← abs_mul]
    exact (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
  refine (sum_le_sum (s := Ioc 0 N) (fun i _ => hi i)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum]
  rw [lt_div_iff₀ hC] at hw
  linarith only [hu N,hr N,mul_le_mul_of_nonneg_left (h N) (abs_nonneg ((v:ℝ)*a-w)),
    mul_le_mul_of_nonneg_left hw.le (Nat.cast_nonneg (α := ℝ) N)]

end NumberTheory.ResiduePatterns
