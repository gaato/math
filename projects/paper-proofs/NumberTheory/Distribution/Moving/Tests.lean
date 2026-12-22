module

public import NumberTheory.Distribution.Counting
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing moving sets against periodic predicates and cutoffs

A sample at stage n is measured in units s n. A multiplier preserves
convergence of counts in all periodic classes up to every cutoff with
a finite limit in these units. This property is closed under Boolean
operations, so it can be used to count words of any fixed length.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.Moving

open Finset Filter Topology

/-- A finite congruence test. -/
def Periodic (P : ℕ → Prop) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ i j, i ≡ j [MOD b] → (P i ↔ P j)

variable {s : ℕ → ℝ} {P Q : ℕ → Prop} {F G : ℕ → ℕ → Prop}
    {M : ℕ → ℕ} {a : ℝ}

theorem periodic_true : Periodic (fun _ => True) :=
  ⟨1,one_pos,fun _ _ _ => Iff.rfl⟩

theorem Periodic.and (hp : Periodic P) (hq : Periodic Q) :
    Periodic (fun i => P i ∧ Q i) := by
  obtain ⟨b,hb,h₁⟩ := hp
  obtain ⟨c,hc,h₂⟩ := hq
  exact ⟨b*c,Nat.mul_pos hb hc,fun i j h =>
    and_congr (h₁ i j (h.of_dvd (dvd_mul_right ..))) (h₂ i j (h.of_dvd (dvd_mul_left ..)))⟩

def mean (s : ℕ → ℝ) (F : ℕ → ℕ → Prop) (M : ℕ → ℕ) (P : ℕ → Prop) (n : ℕ) :=
  (∑ i ∈ Ioc 0 (M n), bit (F n i ∧ P i)) / s n

def HasMeans (s : ℕ → ℝ) (F : ℕ → ℕ → Prop) : Prop :=
  ∀ M : ℕ → ℕ, ∀ a : ℝ, Tendsto (fun n => (M n:ℝ)/s n) atTop (𝓝 a) →
    ∀ P, Periodic P → ∃ c : ℝ, Tendsto (mean s F M P) atTop (𝓝 c)

def Multiplier (s : ℕ → ℝ) (F : ℕ → ℕ → Prop) : Prop :=
  ∀ G, HasMeans s G → HasMeans s (fun n i => G n i ∧ F n i)

theorem hasMeans_true (hs : Tendsto s atTop atTop) : HasMeans s (fun _ _ => True) := by
  rintro M a hM P ⟨b,hb,hP⟩
  let c := (∑ r ∈ range b,bit (P (1+r))) / (b:ℝ)
  have he (j : ℕ) : |(∑ r ∈ range b, bit (P (1+(r+b*j)))) - b*c| ≤ (b:ℝ)*0 := by
    have h (r : ℕ) : P (1+(r+b*j)) ↔ P (1+r) := by
      apply hP
      rw [← add_assoc]
      simp [Nat.ModEq,Nat.add_mul_mod_self_left]
    simp [h,c,mul_div_cancel₀ _ (show (b:ℝ) ≠ 0 by positivity)]
  have he' (N : ℕ) : |(∑ i ∈ Ioc 0 N, bit (P i)) - N*c| ≤ b*(1+|c|) := by
    rw [show Ioc 0 N = Ico 1 (N+1) by ext; simp; omega,sum_Ico_eq_sum_range]
    simpa using block_error (P := fun r => P (1+r)) hb le_rfl he N
  refine ⟨a*c,?_⟩
  have hd : Tendsto (fun n => mean s (fun _ _ => True) M P n - M n/s n*c)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := (b:ℝ)*(1+|c|))).div_atTop hs)
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
    simp only [mean,true_and,Real.norm_eq_abs,div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right (he' _) hn.le
  simpa only [sub_add_cancel,zero_add] using hd.add (hM.mul_const c)

theorem Multiplier.means (h : Multiplier s F) (hs : Tendsto s atTop atTop) : HasMeans s F := by
  simpa only [true_and] using h _ (hasMeans_true hs)

theorem Multiplier.count (h : Multiplier s F) (hs : Tendsto s atTop atTop)
    (hm : Tendsto (fun n => (M n:ℝ)/s n) atTop (𝓝 a)) :
    ∃ c : ℝ, Tendsto (fun n => (∑ i ∈ Ioc 0 (M n), bit (F n i))/s n) atTop (𝓝 c) := by
  obtain ⟨c,hc⟩ := h.means hs M a hm _ periodic_true
  exact ⟨c,hc.congr fun n => by simp only [mean,and_true]⟩

theorem Multiplier.congr (hf : Multiplier s F) (h : ∀ n i, F n i ↔ G n i) :
    Multiplier s G := (show F = G by funext n i; exact propext (h n i)) ▸ hf

theorem Multiplier.and (hf : Multiplier s F) (hg : Multiplier s G) :
    Multiplier s (fun n i => F n i ∧ G n i) := by
  intro H hh
  simpa only [and_assoc] using hg _ (hf H hh)

theorem Multiplier.not (hf : Multiplier s F) : Multiplier s (fun n i => ¬F n i) := by
  intro H hh M a hm P hp
  obtain ⟨x,hx⟩ := hh M a hm P hp
  obtain ⟨y,hy⟩ := hf H hh M a hm P hp
  refine ⟨x-y,(hx.sub hy).congr fun n => ?_⟩
  rw [mean,mean,mean,← sub_div,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : F n i <;> simp [hi]

theorem Multiplier.or (hf : Multiplier s F) (hg : Multiplier s G) :
    Multiplier s (fun n i => F n i ∨ G n i) :=
  (hf.not.and hg.not).not.congr (fun _ _ => by tauto)

theorem Multiplier.all (D : Finset ℕ) {R : ℕ → ℕ → ℕ → Prop}
    (h : ∀ j ∈ D, Multiplier s (R j)) :
    Multiplier s (fun n i => ∀ j ∈ D, R j n i) := by
  induction D using Finset.induction_on with
  | empty => intro G hg; simpa using hg
  | @insert j D hj ih =>
    have hj' := h j (mem_insert_self ..)
    have hD := ih (fun k hk => h k (mem_insert_of_mem hk))
    exact (hj'.and hD).congr (fun _ _ => by simp only [forall_mem_insert])

theorem Multiplier.some (D : Finset ℕ) {R : ℕ → ℕ → ℕ → Prop}
    (h : ∀ j ∈ D, Multiplier s (R j)) :
    Multiplier s (fun n i => ∃ j ∈ D, R j n i) :=
  (Multiplier.all D (R := fun j n i => ¬R j n i) (fun j hj => (h j hj).not)).not.congr
    (fun _ _ => by simp)

theorem periodic (hp : Periodic P) : Multiplier s (fun _ i => P i) := by
  intro G hg M a hm Q hq
  obtain ⟨c,hc⟩ := hg M a hm _ (hp.and hq)
  exact ⟨c,hc.congr fun _ => by simp only [mean,and_assoc]⟩

theorem cutoff (hs : ∀ n, 0 < s n)
    (hm : Tendsto (fun n => (M n:ℝ)/s n) atTop (𝓝 a)) :
    Multiplier s (fun n i => i ≤ M n) := by
  intro G hg N b hn P hp
  have H : Tendsto (fun n => (↑(min (N n) (M n)):ℝ)/s n) atTop (𝓝 (min b a)) := by
    refine (hn.min hm).congr fun n => ?_
    rw [Nat.cast_min,min_div_div_right (hs n).le]
  obtain ⟨c,hc⟩ := hg _ _ H P hp
  refine ⟨c,hc.congr fun n => ?_⟩
  have he : Ioc 0 (min (N n) (M n)) = (Ioc 0 (N n)).filter (· ≤ M n) := by
    ext; simp; omega
  rw [mean,mean,he,sum_filter]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ≤ M n <;> simp [hi]

theorem shift_limit (hs : Tendsto s atTop atTop) (hp : ∀ n, 0 < s n)
    (hm : Tendsto (fun n => (M n:ℝ)/s n) atTop (𝓝 a)) (j : ℕ) :
    Tendsto (fun n => (↑(M n-j):ℝ)/s n) atTop (𝓝 a) := by
  have hd := hm.sub ((tendsto_const_nhds (x := (j:ℝ))).div_atTop hs)
  rw [sub_zero] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hd hm (fun n => ?_) (fun n => ?_)
  · rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (hp n).le
    rw [sub_le_iff_le_add]
    exact_mod_cast (show M n ≤ M n-j+j by omega)
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (hp n).le

theorem shifted_cutoff (hs : Tendsto s atTop atTop) (hp : ∀ n, 0 < s n)
    (hm : Tendsto (fun n => (M n:ℝ)/s n) atTop (𝓝 a)) (j : ℕ) :
    Multiplier s (fun n i => i+j ≤ M n) := by
  have h := cutoff hp (shift_limit hs hp hm j)
  intro G hg N b hn P hP
  obtain ⟨c,hc⟩ := h _ hg N b hn P hP
  refine ⟨c,hc.congr fun n => ?_⟩
  unfold mean
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := (mem_Ioc.mp hi).1
  simp only [show i ≤ M n-j ↔ i+j ≤ M n by omega]

end NumberTheory.Distribution.Moving
