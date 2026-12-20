module

public import NumberTheory.ResiduePatterns.Separation
public import NumberTheory.ResiduePatterns.Sieve

/-!
# Closure of approximations under linear combinations
-/

@[expose] public section
namespace NumberTheory.ResiduePatterns

open Finset Filter Distribution
open scoped Topology

/-- Approximation in absolute mean, uniformly in the interval length.
The coefficient records how a single marked prime changes the sum. -/
def Approx (f : ℕ → ℝ) (c : ℤ) : Prop :=
  ∃ M : ℕ, ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, M < p) →
    ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ (∀ p ∈ S, d.Coprime p) ∧
    ∃ t : ℕ → ℝ, Pattern S d t c ∧
      ∀ N : ℕ, ∑ n ∈ Ioc 0 N, |f n - t n| ≤ N * ε

variable {f g : ℕ → ℝ} {c b : ℤ}

theorem Approx.add (hf : Approx f c) (hg : Approx g b) :
    Approx (fun n => f n + g n) (c+b) := by
  obtain ⟨M,hf⟩ := hf
  obtain ⟨L,hg⟩ := hg
  refine ⟨max M L,fun S hs he ε hε => ?_⟩
  obtain ⟨d,hd,hp,t,ht,h⟩ := hf S hs (fun p hp => (max_lt_iff.mp (he p hp)).1) _ (half_pos hε)
  obtain ⟨e,hu,hq,w,hw,k⟩ := hg S hs (fun p hp => (max_lt_iff.mp (he p hp)).2) _ (half_pos hε)
  refine ⟨d*e,Nat.mul_pos hd hu,fun p hp' => (hp p hp').mul_left (hq p hp'),_,ht.add hw,?_⟩
  intro N
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, (|f n - t n| + |g n - w n|) := by
      apply sum_le_sum
      intro n _
      rw [add_sub_add_comm]
      exact abs_add_le ..
    _ ≤ _ := by rw [sum_add_distrib]; linarith only [h N,k N]

theorem Approx.mul_uniform (hf : Approx f c) :
    ∃ M : ℕ, ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, M < p) →
      ∀ v : ℤ, ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ (∀ p ∈ S, d.Coprime p) ∧
        ∃ t : ℕ → ℝ, Pattern S d t (v*c) ∧
          ∀ N : ℕ, ∑ n ∈ Ioc 0 N, |(v:ℝ)*f n - t n| ≤ N*ε := by
  obtain ⟨M,hf⟩ := hf
  refine ⟨M,fun S hs he v ε hε => ?_⟩
  have ha : (0:ℝ) < |(v:ℝ)|+1 := by positivity
  obtain ⟨d,hd,hp,t,ht,h⟩ := hf S hs he _ (div_pos hε ha)
  refine ⟨d,hd,hp,_,ht.mul v,?_⟩
  intro N
  simp_rw [← mul_sub,abs_mul,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (h N) (abs_nonneg (v:ℝ))).trans ?_
  field_simp
  nlinarith [show (0:ℝ) ≤ N * ε by positivity]

theorem Approx.mul (hf : Approx f c) (a : ℤ) : Approx (fun n => (a:ℝ) * f n) (a*c) := by
  obtain ⟨M,hM⟩ := hf.mul_uniform
  exact ⟨M,fun S hs h => hM S hs h a⟩

/-- The scale may depend on the marked primes and on the error budget.
This allows irrational weights. The marked coefficient must survive
reduction modulo every selected prime. -/
def ScaledApprox (f : ℕ → ℝ) : Prop :=
  ∃ M : ℕ, ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, M < p) →
    ∀ ε : ℝ, 0 < ε → ∃ v : ℝ, 1 ≤ |v| ∧ ∃ c : ℤ, (∀ p ∈ S, ¬ (p:ℤ) ∣ c) ∧
      ∃ d : ℕ, 0 < d ∧ (∀ p ∈ S, d.Coprime p) ∧
      ∃ t : ℕ → ℝ, Pattern S d t c ∧
        ∀ N : ℕ, ∑ n ∈ Ioc 0 N, |v*f n - t n| ≤ N * ε

theorem Approx.scaled (hf : Approx f c) (hc : c ≠ 0) : ScaledApprox f := by
  obtain ⟨M,hM⟩ := hf
  refine ⟨max M c.natAbs,fun S hs h ε he => ⟨1,by simp,c,?_,?_⟩⟩
  · exact fun p hp hv => (max_lt_iff.mp (h p hp)).2.not_ge
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (Int.natCast_dvd.mp hv))
  simpa only [one_mul] using hM S hs (fun p hp => (max_lt_iff.mp (h p hp)).1) ε he

theorem ScaledApprox.periodic (hf : ScaledApprox f) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ ∃ t : ℕ → ℝ, Pattern ∅ d t 0 ∧
      ∀ N : ℕ, ∑ n ∈ Ioc 0 N, |f n - t n| ≤ N * ε := by
  obtain ⟨M,hM⟩ := hf
  obtain ⟨v,hv,c,_,d,hd,_,t,ht,h⟩ := hM ∅ (by simp) (by simp) ε he
  refine ⟨d,hd,fun n => t n / v,?_,fun N => ?_⟩
  · intro n m h
    obtain ⟨g,hg,_⟩ := ht n m h
    refine ⟨g,?_,by simp⟩
    simp only [sum_empty] at hg
    simp only [sub_eq_zero.mp hg,sub_self,sum_empty]
  refine le_trans (sum_le_sum ?_) (h N)
  intro n _
  have hp := abs_pos.mp (zero_lt_one.trans_le hv)
  rw [show f n - t n/v = (v*f n - t n)/v by field_simp,abs_div]
  exact div_le_self (abs_nonneg _) hv

end NumberTheory.ResiduePatterns
