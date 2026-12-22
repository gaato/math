module

public import ArithmeticDerivative.Conjectures.Collisions.Rational
public import NumberTheory.AdditiveFunctions.MeanDifference
public import Mathlib.NumberTheory.PrimeCounting
import NumberTheory.AdditiveFunctions.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From small prime numerators to small total variation

Summing a completely additive majorant through N is evaluation at N!.
Legendre's bound then controls the total cost of the residues. On a dyadic
interval the signed increments telescope, so only decreases need to be bounded.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Rational

open Finset Filter Topology NumberTheory.AdditiveFunctions

variable {L : ℕ → ℚ} {n X : ℕ}

/-- S(X) in the rational collision criterion, using reduced numerators. -/
def primeMass (L : ℕ → ℚ) (X : ℕ) : ℝ :=
  ∑ p ∈ X.primesLE, |((L p).num : ℝ)| / p

theorem primeMass_nonneg (L : ℕ → ℚ) (X : ℕ) : 0 ≤ primeMass L X :=
  sum_nonneg fun _ _ => by positivity

theorem primeMass_mono (L : ℕ → ℚ) : Monotone (primeMass L) := by
  intro a b hab
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro p hp
  obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨hle.trans hab,hp⟩

/-- The nonnegative ratio S(X)/X has lower limit zero. We use a frequent
inequality so that a ratio tending to infinity cannot satisfy the hypothesis. -/
def SmallPrimeMass (L : ℕ → ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℕ in atTop, primeMass L X < ε*X

theorem SmallPrimeMass.of_tendsto
    (hs : Tendsto (fun X => primeMass L X / X) atTop (𝓝 0)) : SmallPrimeMass L := by
  intro ε hε
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop 0,hs.eventually (gt_mem_nhds hε)] with X hX hx
  exact (div_lt_iff₀ (by positivity : (0:ℝ) < X)).mp hx

/-- Round a good cutoff down to an even one. -/
theorem SmallPrimeMass.even (hs : SmallPrimeMass L) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ X : ℕ in atTop, primeMass L (2*X) < ε*X := by
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨Y,hY,hy⟩ := frequently_atTop.mp (hs (ε/3) (by positivity)) (2*N+2)
  refine ⟨Y/2,by omega,((primeMass_mono L (show 2*(Y/2) ≤ Y by omega)).trans_lt hy).trans_le ?_⟩
  have he : (Y:ℝ) ≤ 3*(↑(Y/2:ℕ):ℝ) := by exact_mod_cast (show Y ≤ 3*(Y/2) by omega)
  linarith only [mul_le_mul_of_nonneg_left he hε.le]

private def weight (L : ℕ → ℚ) (n : ℕ) : ℝ :=
  additive (fun p => (L p).num.natAbs) n

private theorem weight_nonneg (L : ℕ → ℚ) (n : ℕ) : 0 ≤ weight L n :=
  Nat.cast_nonneg _

private theorem weight_sum (L : ℕ → ℚ) (n : ℕ) :
    weight L n = ∑ p ∈ n.primeFactors, |((L p).num : ℝ)| * n.factorization p := by
  simp only [weight,additive,Finsupp.sum,Nat.support_factorization,Nat.cast_sum,
    Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]

private theorem cost_le (L : ℕ → ℚ) (n : ℕ) : (cost L n : ℝ) ≤ weight L n := by
  rw [weight_sum,cost,Rat.cast_sum]
  refine sum_le_sum fun p hp => ?_
  have he : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  rw [Rat.cast_abs,Rat.cast_intCast]
  exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast he)

private theorem abs_le_weight (h : AdditiveSlope L) (hn : 0 < n) :
    |(L n : ℝ)| ≤ weight L n := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one =>
    have he := h 1 1 hn hn
    simp only [one_mul] at he
    rw [show L 1 = 0 by linarith,Rat.cast_zero,abs_zero]
    exact weight_nonneg _ _
  | prime p hp =>
    rw [weight_sum,hp.primeFactors,Finset.sum_singleton,hp.factorization,
      Finsupp.single_eq_same,Nat.cast_one,mul_one,Rat.cast_def,abs_div,
      abs_of_nonneg (show (0:ℝ) ≤ (L p).den by positivity)]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast (L p).den_pos)
  | mul a b ia ib =>
    have ha : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn.ne')
    have hb : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne')
    rw [h _ _ ha hb,Rat.cast_add,weight,additive_mul _ ha.ne' hb.ne',Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (ia ha) (ib hb))

private theorem sum_weight (L : ℕ → ℚ) (X : ℕ) :
    ∑ i ∈ Ioc 0 X, weight L i = weight L X.factorial := by
  induction X with
  | zero => simp [weight,additive]
  | succ X ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le X),ih,Nat.factorial_succ,add_comm]
    unfold weight
    rw [additive_mul _ (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),Nat.cast_add]

private theorem sum_weight_le (L : ℕ → ℚ) (X : ℕ) :
    ∑ i ∈ Ioc 0 X, weight L i ≤ 2 * X * primeMass L X := by
  rw [sum_weight,weight_sum,primeMass,mul_sum]
  have hs : X.factorial.primeFactors ⊆ X.primesLE := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨hp.dvd_factorial.mp hd,hp⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    (sum_le_sum fun p hp => ?_)
  have hp := (Nat.mem_primesLE.mp hp).2
  have ht : X.factorial.factorization p * p ≤ 2*X := by
    have hb := hp.two_le
    have hl := Nat.sub_one_mul_factorization_factorial (n := X) hp
    have hd := Nat.mul_le_mul_right (X.factorial.factorization p)
      (show p ≤ 2*(p-1) by omega)
    nlinarith only [hd,hl,Nat.sub_le X (p.digits X).sum]
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [← mul_div_assoc,le_div_iff₀ hp',mul_assoc,mul_comm (2 * (X:ℝ))]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (abs_nonneg _)

variable {C : ℝ}

private theorem increment (h : AdditiveSlope L) (hC : 0 ≤ C) (hx : 0 < X) (hn : X ≤ n)
    (hd : (n:ℝ)*L n - (n+1:ℕ)*(L (n+1):ℝ) ≤
      cost L n + (cost L (n+1):ℝ) + |(L (n+1):ℝ)| + C) :
    X * |(L (n+1) : ℝ) - L n| ≤
      X * ((L (n+1) : ℝ) - L n) + 2 * (2 * weight L n + 2 * weight L (n+1) + C) := by
  push_cast at hd
  have h₂ := (le_abs_self _).trans (abs_le_weight h (hx.trans_le hn))
  have hp : (0:ℝ) < X := by positivity
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,abs_le]
  have ht : (X:ℝ) * (L n - (L (n+1):ℝ)) ≤ 2 * weight L n + 2 * weight L (n+1) + C := by
    rcases le_total (L n : ℝ) (L (n+1) : ℝ) with hle|hle
    · exact (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hle)).trans
        (by have := weight_nonneg L n; have := weight_nonneg L (n+1); positivity)
    · have he : (X:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (hn.trans (Nat.le_succ n))
      refine (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hle)).trans ?_
      linarith [cost_le L n,cost_le L (n+1),abs_le_weight h (Nat.succ_pos n)]
  constructor <;> linarith [weight_nonneg L n,weight_nonneg L (n+1)]

private theorem dyadic (h : AdditiveSlope L) (hC : 0 ≤ C) (hx : 0 < X)
    (hd : ∀ n : ℕ, X ≤ n → n < 2*X → (n:ℝ)*L n - (n+1:ℕ)*(L (n+1):ℝ) ≤
      cost L n + (cost L (n+1):ℝ) + |(L (n+1):ℝ)| + C) :
    variation (fun n => (L n : ℝ)) (2*X) ≤
      variation (fun n => (L n : ℝ)) X + (L 2:ℝ) + 2*C + 32 * primeMass L (2*X) := by
  let f (n : ℕ) : ℝ := L n
  have ht : X ≤ 2*X := by omega
  have hs := sum_le_sum (s := Ico X (2*X)) fun n hn =>
    increment h hC hx (mem_Ico.mp hn).1 (hd n (mem_Ico.mp hn).1 (mem_Ico.mp hn).2)
  rw [← mul_sum,sum_Ico_eq_sub _ ht,sum_add_distrib,← mul_sum,
    sum_Ico_sub f ht,← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sum_Ico_add' (weight L),sum_const,Nat.card_Ico,show 2*X-X = X by omega,nsmul_eq_mul] at hs
  have he : f (2*X) - f X = L 2 := by simp [f,h _ _ (by decide : 0 < 2) hx]
  rw [he] at hs
  have hw (s : Finset ℕ) (hs : s ⊆ Ioc 0 (2*X)) :
      ∑ i ∈ s, weight L i ≤ 2 * (2*(X:ℝ)) * primeMass L (2*X) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_mul]
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => weight_nonneg _ _)).trans
      (sum_weight_le L _)
  have h₁ := hw (Ico X (2*X)) (by intro i; simp only [mem_Ico,mem_Ioc]; omega)
  have h₃ := hw (Ico (X+1) (2*X+1)) (by intro i; simp only [mem_Ico,mem_Ioc]; omega)
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < X)).mp
  unfold variation
  linarith only [hs,h₁,h₃]

/-- A sublinear excess over the residue costs and next absolute slope
forces sublinear variation when the prime mass is sublinear. -/
theorem variation_limit (h : AdditiveSlope L)
    (hs : Tendsto (fun X => primeMass L X / X) atTop (𝓝 0))
    (hd : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*L n - (n+1:ℕ)*(L (n+1):ℝ) ≤
        cost L n + (cost L (n+1):ℝ) + |(L (n+1):ℝ)| + δ*n) :
    Tendsto (fun n => variation (fun i => (L i:ℝ)) n / n) atTop (𝓝 0) := by
  refine dyadic_limit (variation_mono _) (variation_nonneg _) fun ε hε => ?_
  have ht : Tendsto (fun X : ℕ => ((L 2:ℝ) + 32 * primeMass L X) / X) atTop (𝓝 0) := by
    simpa only [add_div,mul_div_assoc,mul_zero,add_zero] using
      (tendsto_natCast_atTop_atTop.const_div_atTop (L 2:ℝ)).add (hs.const_mul 32)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd (ε/8) (by positivity))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,eventually_gt_atTop 0] with X hX hm hx
  have hb := hM (2*X) (by omega)
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < ↑(2*X:ℕ)),Nat.cast_mul,Nat.cast_ofNat] at hb
  refine (dyadic h (C := ε/8*(2*X)) (by positivity) hx ?_).trans (by linarith only [hb])
  intro n hn hn'
  exact (hN n (hX.trans hn)).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hn'.le : (n:ℝ) ≤ 2*X) (by positivity)) _)

/-- Sublinear excess and a small prime mass along a subsequence give
arbitrarily small mean variation on arbitrarily late dyadic intervals. -/
theorem small_dyadic_variation (h : AdditiveSlope L) (hs : SmallPrimeMass L)
    (hd : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*L n - (n+1:ℕ)*(L (n+1):ℝ) ≤
        cost L n + (cost L (n+1):ℝ) + |(L (n+1):ℝ)| + δ*n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ X : ℕ in atTop, variation (fun i => (L i:ℝ)) (2*X) -
      variation (fun i => (L i:ℝ)) X < ε*X := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd (ε/8) (by positivity))
  have ht := (tendsto_natCast_atTop_atTop.const_div_atTop (L 2:ℝ)).eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity))
  refine ((hs.even (ε := ε/128) (by positivity)).and_eventually
    (ht.and (eventually_gt_atTop N))).mono ?_
  rintro X ⟨hS,hb,hX⟩
  have hx := Nat.zero_lt_of_lt hX
  change (L 2:ℝ) / X < ε/4 at hb
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < X)] at hb
  have hv := dyadic h (C := ε/8*(2*X)) (by positivity) hx (fun n hn hn' =>
    (hN n (hX.le.trans hn)).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hn'.le : (n:ℝ) ≤ 2*X) (by positivity)) _))
  linarith only [hv,hb,hS]

end ArithmeticDerivative.Collision.Rational
