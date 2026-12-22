module

public import ArithmeticDerivative.Concentration.Windows.Agreement
public import ArithmeticDerivative.Concentration.Phase.Tails
public import NumberTheory.Distribution.DyadicPatterns.Table
public import NumberTheory.Distribution.PrimeArcs.Products
public import NumberTheory.Distribution.Moving.Freezing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The periodic table at a specified multiplier

The two truncations are identical: each retained odd prime power
contributes one copy of 1/p up to the capped valuation. All levels of
the dyadic grid then share the same odd multiplier.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real Filter Topology NumberTheory.Distribution
open NumberTheory.Distribution.PrimeArcs
open NumberTheory.PrimeSeries NumberTheory.Correlations

variable {a : ℝ} {R j k : ℕ}

theorem oddPart_capped (R n : ℕ) :
    oddPart R n = cappedSum (odds (R+1)) (fun p => Nat.log p R) n := by
  classical
  have he (q : ℕ) : (cap (Nat.log q R) q n : ℝ) / q =
      ∑ _ ∈ Ioc 0 (cap (Nat.log q R) q n), 1/(q:ℝ) := by
    simp [div_eq_mul_inv]
  have hi (z : Index) : mass z * bit (modulus z ∣ n) =
      if modulus z ∣ n then mass z else 0 := by
    split <;> simp_all
  simp only [oddPart,cappedSum,he,hi,← sum_filter]
  rw [sum_sigma']
  refine sum_bij (fun z _ => ⟨p z.1,z.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    simp only [mem_filter,mem_powers] at hz
    have hl : p z.1 ≤ R := (Nat.le_self_pow hz.1.1.1.ne' _).trans hz.1.1.2
    have hp := (prime z.1).two_le
    exact mem_sigma.mpr ⟨odds_iff.mpr ⟨prime _,by dsimp; omega,by dsimp; omega⟩,mem_Ioc.mpr
      ⟨hz.1.1.1,(le_cap (Nat.le_log_of_pow_le (prime z.1).one_lt hz.1.1.2)).mpr hz.2⟩⟩
  · intro x _ y _ h
    exact Prod.ext (p_strict.injective (congrArg Sigma.fst h))
      (congrArg (fun z : Σ _ : ℕ, ℕ => z.2) h)
  rintro ⟨q,i⟩ h
  obtain ⟨hq,hi'⟩ := mem_sigma.mp h
  obtain ⟨hp,hq,hR⟩ := odds_iff.mp hq
  change 3 ≤ q at hq
  change q < R+1 at hR
  obtain ⟨hi',hc⟩ := mem_Ioc.mp hi'
  have hq' : p (Nat.count Nat.Prime q) = q := Nat.nth_count hp
  have hl : i ≤ Nat.log q R := hc.trans (cap_le ..)
  refine ⟨(Nat.count Nat.Prime q,i),?_,by simp [hq']⟩
  rw [mem_filter,mem_filter,mem_powers]
  simp only [modulus,hq']
  exact ⟨⟨⟨hi',(Nat.pow_le_pow_right hp.pos hl).trans
    (Nat.pow_log_le_self q (by omega : R ≠ 0))⟩,by omega⟩,(le_cap hl).mp hc⟩

def meshPeriod (R j : ℕ) := 2^j * Pair.modulus R (odds (R+1))

def weight (a : ℝ) (R j : ℕ) (u : ℕ) (i : ℕ) :=
  exp (log 4 * gamma a *
    DyadicPatterns.table (beta a) (odds (R+1)) (fun p => Nat.log p R) R j u i)

theorem meshPeriod_pos (R j : ℕ) : 0 < meshPeriod R j :=
  Nat.mul_pos (by positivity) (Pair.pos _ (fun _ h => (odds_iff.mp h).1))

theorem weight_pos (a : ℝ) (R j : ℕ) (u : ℕ) (i : ℕ) : 0 < weight a R j u i :=
  exp_pos _

theorem weight_mod (a : ℝ) (u : ℕ) (i b : ℕ) (h : i ≡ b [MOD meshPeriod R j]) :
    weight a R j u i = weight a R j u b := by
  rw [weight,weight,DyadicPatterns.table_mod (E := fun p => Nat.log p R) (fun p _ => Nat.log_le_self p R)
    _ _ h]


theorem layer_rescale (m : ℕ) (a : ℝ) (hk : j ≤ k) (h : ℕ) :
    (2:ℝ)^h * (base a ^ j / base a ^ h * scale m a (k-j+h)) =
      2^j * scale m a k := by
  have he : scale m a k = step a ^ j * scale m a (k-j) := by
    rw [scale,scale,← mul_assoc,mul_comm _ (unitScale m),mul_assoc,← pow_add,
      Nat.add_sub_of_le hk]
  rw [he,scale,scale,pow_add,base,mul_pow,mul_pow]
  have hs := step_pos a
  field_simp

private theorem exact_cap {h v : ℕ} (hv : ¬2 ∣ v) (hl : h ≤ R+j) :
    cap (R+j) 2 (2^h*v) = h := by
  refine le_antisymm (Nat.le_of_not_gt fun ht => hv ?_) ((le_cap hl).mpr (dvd_mul_right ..))
  have he := (Nat.pow_dvd_pow 2 (show h+1 ≤ cap (R+j) 2 (2^h*v) from ht)).trans (cap_dvd ..)
  rw [pow_succ,Nat.mul_dvd_mul_iff_left (by positivity)] at he
  exact he

theorem log_base (a : ℝ) : log (base a) = gamma a * log 2 := by
  rw [base,log_mul (by norm_num) (step_pos a).ne',step,log_exp]
  ring

theorem layer_weight (ha : topRate < a) {u : ℕ} (hk : j ≤ k)
    (hmod : 2^k ≡ u [MOD Phase.period R]) {v h : ℕ} (hv : ¬2 ∣ v)
    (hl : h ≤ R+j) :
    weight a R j u (2^h*v) * (base a ^ j / base a ^ h) =
      exp (residueScore a R (2^(k-j+h)*v % Phase.period R)) := by
  have hr := Nat.mod_modEq (2^(k-j+h)*v) (Phase.period R)
  have hw : 2^j * (2^(k-j+h)*v+1) ≡ u*(2^h*v)+2^j [MOD Phase.period R] := by
    rw [mul_add,mul_one,← mul_assoc,← pow_add,← add_assoc,Nat.add_sub_of_le hk,pow_add,mul_assoc]
    exact (hmod.mul_right _).add_right _
  rw [residueScore,oddPart_periodic hr,oddPart_periodic (hr.add_right 1),oddPart_mul,
    ← oddPart_mul R j (2^(k-j+h)*v+1),oddPart_periodic hw,weight,DyadicPatterns.table,
    ← oddPart_capped,← oddPart_capped,oddPart_mul,exact_cap hv hl]
  have hb := base_pos a
  apply log_injOn_pos (by exact mul_pos (exp_pos _) (div_pos (pow_pos hb _) (pow_pos hb _)))
    (exp_pos _)
  rw [log_mul (exp_pos _).ne' (by positivity), log_exp,log_exp,
    log_div (by positivity) (by positivity),log_pow,log_pow,log_base,score]
  have hβ : gamma a * beta a = gamma a - 1 := by
    have hp := topRate_pos
    have hap := hp.trans ha
    rw [gamma,beta]
    field_simp
  have h4 : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  rw [h4]
  linear_combination -2 * log 2 * oddPart R (u * (2^h*v) + 2^j) * hβ

end ArithmeticDerivative.Collision.Ordinary.Phase
