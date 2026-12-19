module

public import NumberTheory.Counting.Rankin
public import NumberTheory.PrimeSets

/-!
# Counting numbers with no prime factor above exp(B √log N)
-/

@[expose] public section
namespace NumberTheory.Rankin

noncomputable section
open Finset Filter Real Topology
open scoped Classical

variable {N p : ℕ} {A B t : ℝ}

def smooth (K N : ℕ) := supported (fun _ => True) (primesBelow K) N

theorem mem_smooth {n K : ℕ} : n ∈ smooth K N ↔
    0 < n ∧ n ≤ N ∧ ∀ p : ℕ, p.Prime → p ∣ n → p < K := by
  simp only [smooth,supported,mem_filter,mem_Ioc,true_and,Finset.subset_iff,
    mem_primesBelow,Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hl,hu⟩,h⟩
    exact ⟨hl,hu,fun p hp hd => (h ⟨hp,hd,hl.ne'⟩).1⟩
  exact fun ⟨hl,hu,h⟩ => ⟨⟨hl,hu⟩,fun p ⟨hp,hd,_⟩ => ⟨h p hp hd,hp⟩⟩

theorem loss_smooth (hp : p.Prime) (ht : 0 < t) (ha : 0 < A) (ha' : 2*A ≤ t)
    (hle : (p:ℝ) ≤ exp (B*t)) :
    loss (log p * (1-A/t)) ≤ 4 * exp (B*A) / p := by
  have h₁ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₂ : (1:ℝ) < p := by linarith
  have hd : 1/2 ≤ 1 - A/t := by
    have : A/t ≤ 1/2 := (div_le_iff₀ ht).mpr (by linarith)
    linarith
  have hpos := log_pos h₂
  let x := log p * (1-A/t)
  have hx : 0 < x := mul_pos hpos (by linarith)
  have hb : 4/3 ≤ exp x := calc
    _ ≤ √(p:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    _ = exp (log p * (1/2)) := by rw [sqrt_eq_rpow,rpow_def_of_pos (by positivity)]
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hpos.le)
  have hq : (p:ℝ) ≤ exp (B*A) * exp x := by
    have hl := (log_le_iff_le_exp (by positivity : 0 < (p:ℝ))).mpr hle
    rw [← exp_add,← log_le_iff_le_exp (by positivity)]
    unfold x
    have := mul_le_mul_of_nonneg_right hl (div_nonneg ha.le ht.le)
    rw [show B*t*(A/t) = B*A by field_simp] at this
    linarith
  refine (loss_le hx).trans ?_
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hb (exp_pos (B*A)).le]

theorem smooth_loss (ha : 0 < A) (hb : 0 < B) :
    ∀ᶠ t : ℝ in atTop, (∑ p ∈ primesBelow ⌈exp (B*t)⌉₊, loss (log p * (1-A/t))) ≤ t := by
  obtain ⟨C,hC⟩ := Counting.prime_sum_bound (by positivity : 0 < 4 * exp (B*A))
    (by positivity : (0:ℝ) < 1/(2*B))
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (2*A),
    eventually_ge_atTop (2*C+1/B)] with t ht ha' hc
  let K := ⌈exp (B*t)⌉₊
  have hk : 0 < K := Nat.ceil_pos.mpr (exp_pos _)
  have hlog : log K ≤ B*t+1 := by
    rw [log_le_iff_le_exp (by positivity),exp_add]
    exact (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by
      nlinarith [one_le_exp_iff.mpr (mul_pos hb ht).le,add_one_le_exp 1])
  refine le_trans (sum_le_sum (fun p hp => loss_smooth (mem_primesBelow.mp hp).2 ht ha ha'
    (Nat.lt_ceil.mp (mem_primesBelow.mp hp).1).le)) ((hC K hk).trans ?_)
  have h := mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ 1/(2*B))
  rw [show (B*t+1)*(1/(2*B)) = (t+1/B)/2 by field_simp] at h
  linarith

def rootLog (N : ℕ) := √(log N)

theorem rootLog_top : Tendsto rootLog atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem rootLog_sq (N : ℕ) : rootLog N ^ 2 = log N := sq_sqrt (log_natCast_nonneg N)

/-- The two exponential scales are independent. -/
theorem smooth_small (ha : 0 < A) (hb : 0 < B) :
    ∀ᶠ N : ℕ in atTop,
      ((smooth ⌈exp (B*rootLog N)⌉₊ N).card:ℝ) ≤ N * exp (-(A*rootLog N)) := by
  have hm : Removes (fun _ => True) (fun _ => 1) := fun p _ =>
    ⟨Nat.one_pos,fun _ _ hd => ⟨by simpa, trivial⟩⟩
  filter_upwards [eventually_gt_atTop 0,rootLog_top.eventually (eventually_gt_atTop (A+1)),
    rootLog_top.eventually (smooth_loss (by linarith : 0 < A+1) hb)] with N hn ht he
  have ht' : 0 < rootLog N := by linarith
  have hd : 0 < 1-(A+1)/rootLog N := sub_pos.mpr ((div_lt_one ht').mpr ht)
  have hs : PrimeSet (primesBelow ⌈exp (B*rootLog N)⌉₊) := fun _ h => (mem_primesBelow.mp h).2
  refine (card_bound hm hs hd hn (Subset.refl _)).trans ?_
  simp only [Nat.cast_one,one_mul]
  rw [← exp_log (by positivity : 0 < (N:ℝ))] -- restore the same log below
  rw [log_exp,← exp_add,exp_le_exp]
  have h : log N * ((A+1)/rootLog N) = (A+1)*rootLog N := by
    rw [← rootLog_sq]
    field_simp
  linarith

/-- Each cofactor admits at most one sufficiently large prime extension. -/
def UniqueAbove (P : ℕ → Prop) (K : ℝ) : Prop :=
  ∀ m p q : ℕ, 0 < m → p.Prime → q.Prime → K ≤ p → K ≤ q →
    P (m*p) → P (m*q) → p = q

theorem rough_card {P : ℕ → Prop} {K : ℝ} (hK : 0 < K) (h : UniqueAbove P K)
    {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n ∧ n ≤ N ∧ P n ∧ n ∉ smooth ⌈K⌉₊ N) :
    (S.card:ℝ) ≤ N/K := by
  have ex (n : ℕ) (hn : n ∈ S) : ∃ m p : ℕ, n = m*p ∧ 0 < m ∧
      m ≤ ⌊(N:ℝ)/K⌋₊ ∧ p.Prime ∧ K ≤ p := by
    obtain ⟨hl,hu,_,hx⟩ := hS n hn
    rw [mem_smooth] at hx
    have he : ¬∀ p : ℕ, p.Prime → p ∣ n → p < ⌈K⌉₊ := fun h => hx ⟨hl,hu,h⟩
    push Not at he
    obtain ⟨p,hp,⟨m,rfl⟩,hk⟩ := he
    have ht : K ≤ p := Nat.ceil_le.mp hk
    refine ⟨m,p,mul_comm ..,Nat.pos_of_mul_pos_left hl,Nat.le_floor ?_,hp,ht⟩
    rw [le_div_iff₀' hK]
    exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg m)).trans (by exact_mod_cast hu)
  choose! m p hm using ex
  have hc : S.card ≤ (Ioc 0 ⌊(N:ℝ)/K⌋₊).card := by
    refine card_le_card_of_injOn m ?_ ?_
    · exact fun n hn => mem_Ioc.mpr ⟨(hm n hn).2.1,(hm n hn).2.2.1⟩
    intro n hn r hr he
    obtain ⟨hn',hm',_,hp,ht⟩ := hm n hn
    obtain ⟨hr',_,_,hq,hv⟩ := hm r hr
    rw [← he] at hr'
    have h₁ := (hS n hn).2.2.1
    have h₂ := (hS r hr).2.2.1
    rw [hn'] at h₁
    rw [hr'] at h₂
    exact hn'.trans ((congrArg (m n * ·) (h _ _ _ hm' hp hq ht hv h₁ h₂)).trans hr'.symm)
  rw [Nat.card_Ioc,Nat.sub_zero] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))

theorem uniform (hb : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ (P : ℕ → Prop) (S : Finset ℕ),
      UniqueAbove P (exp ((B+1)*rootLog N)) → (∀ n ∈ S, 0 < n ∧ n ≤ N ∧ P n) →
      (S.card:ℝ) ≤ N * exp (-(B*rootLog N)) := by
  have hb' : 0 < B+1 := by linarith
  filter_upwards [smooth_small hb' hb',rootLog_top.eventually (eventually_ge_atTop 1)]
    with N hs hn P S h hS
  let K := exp ((B+1)*rootLog N)
  have hr := rough_card (exp_pos _) h (S := S \ smooth ⌈K⌉₊ N)
    (fun n hn => by
      obtain ⟨hn,he⟩ := mem_sdiff.mp hn
      exact ⟨(hS n hn).1,(hS n hn).2.1,(hS n hn).2.2,he⟩)
  have hc := Nat.cast_le (α := ℝ) |>.mpr
    (show (S ∩ smooth ⌈K⌉₊ N).card ≤ (smooth ⌈K⌉₊ N).card from card_le_card inter_subset_right)
  rw [← card_inter_add_card_sdiff S (smooth ⌈K⌉₊ N),Nat.cast_add]
  refine (add_le_add (hc.trans hs) hr).trans ?_
  rw [div_eq_mul_inv,← exp_neg,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← two_mul,show -(B * rootLog N) = rootLog N + -((B+1)*rootLog N) by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (rootLog N)]) (exp_pos _).le

end

end NumberTheory.Rankin
