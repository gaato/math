module

public import ArithmeticDerivative.RationalDynamics.Termination
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Transporting rational orbits to arbitrary real intervals

The positive constants contain two multiplicatively independent elements.
Consequently every nonzero orbit has constant multiples in every interval.
-/

@[expose] public section
namespace ArithmeticDerivative.RationalDynamics

open Function Real UnitPreimages

variable {x c : ℚ} {a b : ℝ}

/-- Two independent positive constants suffice. -/
private theorem independent : Irrational (log (27/4) / log (3125/4)) := by
  rintro ⟨q,hq⟩
  have hp : 0 < log (3125/4) := log_pos (by norm_num)
  have hq' : 0 < q := by
    have : 0 < (q : ℝ) := hq.symm ▸ div_pos (log_pos (by norm_num)) hp
    exact_mod_cast this
  have he : ((27/4 : ℚ) : ℝ)^q.den = ((3125/4 : ℚ) : ℝ)^q.num.natAbs := by
    apply Real.log_injOn_pos (by simp) (by simp)
    rw [Real.log_pow, Real.log_pow, ← Int.cast_natCast q.num.natAbs,
      Int.natAbs_of_nonneg (Rat.num_pos.mpr hq').le]
    rw [Rat.cast_def,div_eq_div_iff (by exact_mod_cast q.den_ne_zero) hp.ne'] at hq
    push_cast
    linarith
  have he' : (27/4 : ℚ)^q.den = (3125/4 : ℚ)^q.num.natAbs := by exact_mod_cast he
  have h := congrArg Rat.num he'
  rw [Rat.num_pow,Rat.num_pow,show (27/4 : ℚ).num = 27 by decide +kernel,
    show (3125/4 : ℚ).num = 3125 by decide +kernel] at h
  have h₃ : (3 : ℕ) ∣ 27^q.den := dvd_pow (by decide) q.den_ne_zero
  rw [show (27 : ℕ)^q.den = 3125^q.num.natAbs by exact_mod_cast h] at h₃
  exact (by decide : ¬(3 : ℕ) ∣ 3125) (Nat.prime_three.dvd_of_dvd_pow h₃)

private theorem log_constants {r : ℝ}
    (h : r ∈ AddSubgroup.closure {log (27/4),log (3125/4)}) :
    ∃ c : ℚ, 0 < c ∧ Dq c = 0 ∧ log (c : ℝ) = r := by
  induction h using AddSubgroup.closure_induction with
  | mem t ht =>
    rcases Set.mem_insert_iff.mp ht with rfl|h
    · exact ⟨27/4,by norm_num,by decide +kernel,by push_cast; rfl⟩
    have he := Set.mem_singleton_iff.mp h
    refine ⟨3125/4,by norm_num,?_,by rw [he]; push_cast; rfl⟩
    have hn : D 3125 = 3125 := D_prime_self (by decide : Nat.Prime 5)
    have hd : D 4 = 4 := D_prime_self Nat.prime_two
    have hv : Dq (((3125 : ℕ) : ℚ) / (4 : ℕ)) = 0 := by
      rw [Dq_div _ _ (by norm_num),Dq_natCast,Dq_natCast,hn,hd,sub_self,zero_div]
    norm_num at hv
    exact hv
  | zero => exact ⟨1,one_pos,Dq_one,by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨c,hc,hd,rfl⟩ := hu
    obtain ⟨d,hd',hd'',rfl⟩ := hv
    exact ⟨c*d,mul_pos hc hd',by rw [constant_mul hd,hd'',mul_zero],
      by rw [Rat.cast_mul,log_mul (by positivity) (by positivity)]⟩
  | neg u _ hu =>
    obtain ⟨c,hc,hd,rfl⟩ := hu
    exact ⟨c⁻¹,inv_pos.mpr hc,by rw [zero_step_iff,slope_inv,(zero_step_iff _).mp hd,neg_zero],
      by rw [Rat.cast_inv,log_inv]⟩

theorem positive_constant_between (ha : 0 < a) (h : a < b) :
    ∃ c : ℚ, 0 < c ∧ Dq c = 0 ∧ a < c ∧ (c : ℝ) < b := by
  obtain ⟨r,hr,hr₁,hr₂⟩ := (dense_addSubgroupClosure_pair_iff.mpr independent).exists_between
    (log_lt_log ha h)
  obtain ⟨c,hc,hd,rfl⟩ := log_constants hr
  exact ⟨c,hc,hd,(log_lt_log_iff ha (by positivity)).mp hr₁,
    (log_lt_log_iff (by positivity) (ha.trans h)).mp hr₂⟩


/-- The rational inputs with property P are dense in the real line. -/
def DenseInputs (P : ℚ → Prop) : Prop := Dense {t : ℝ | ∃ x : ℚ, P x ∧ (x : ℝ) = t}

theorem constants_dense : DenseInputs fun c => c ≠ 0 ∧ Dq c = 0 := by
  have pos {a b : ℝ} (hb : 0 < b) (h : a < b) :
      ∃ c : ℚ, 0 < c ∧ Dq c = 0 ∧ a < c ∧ (c : ℝ) < b := by
    obtain ⟨v,hv,hb'⟩ := exists_between (max_lt h hb)
    obtain ⟨c,hc,hd,h₁,h₂⟩ := positive_constant_between
      ((le_max_right _ _).trans_lt hv) hb'
    exact ⟨_,hc,hd,((le_max_left _ _).trans_lt hv).trans h₁,h₂⟩
  apply dense_iff_exists_between.mpr
  intro a b hab
  by_cases hb : 0 < b
  · obtain ⟨c,hc,hd,h₁,h₂⟩ := pos hb hab
    exact ⟨c,⟨c,⟨hc.ne',hd⟩,rfl⟩,h₁,h₂⟩
  obtain ⟨c,hc,hd,h₁,h₂⟩ := pos (show 0 < -a by linarith) (neg_lt_neg hab)
  exact ⟨-(c : ℝ),⟨-c,⟨neg_ne_zero.mpr hc.ne',by rw [Dq_neg,hd,neg_zero]⟩,
    Rat.cast_neg _⟩,by linarith,by linarith⟩

/-- To obtain density, transport a single nonzero witness by constants. -/
theorem dense_of_scale {P : ℚ → Prop} (hx : x ≠ 0)
    (h : ∀ c : ℚ, c ≠ 0 → Dq c = 0 → P (c*x)) : DenseInputs P := by
  rw [DenseInputs,dense_iff_inter_open]
  intro U ho hu
  obtain ⟨a,ha⟩ := hu
  have hv : ((fun t : ℝ => t*x) ⁻¹' U).Nonempty :=
    ⟨a/x, by simpa [Set.mem_preimage, div_mul_cancel₀ _ (by exact_mod_cast hx : (x : ℝ) ≠ 0)]⟩
  obtain ⟨_,ht,c,⟨hc,hd⟩,rfl⟩ := (show Dense _ from constants_dense).inter_open_nonempty _
    (ho.preimage (continuous_id.mul continuous_const)) hv
  exact ⟨_,ht,c*x,h c hc hd,Rat.cast_mul ..⟩

theorem slopes_dense (s : ℚ) (hs : Squarefree s.den) :
    DenseInputs (fun x => x ≠ 0 ∧ Lq x = s) := by
  obtain ⟨x,hx,rfl⟩ := image_iff.mpr hs
  exact dense_of_scale hx.ne' fun c hc hd => ⟨mul_ne_zero hc hx.ne',
    by rw [Lq_mul hc hx.ne',(zero_step_iff _).mp hd,zero_add]⟩

theorem periods_dense (hx : x ≠ 0) :
    DenseInputs (fun y => minimalPeriod Dq y = minimalPeriod Dq x) :=
  dense_of_scale hx fun _ hc hd => scale_period hd hc x

theorem stopping_dense {j : ℕ} (h : Dq^[j] x ≠ 0) (h' : Dq^[j+1] x = 0) :
    DenseInputs (fun y => Dq^[j] y ≠ 0 ∧ Dq^[j+1] y = 0) := by
  have hx : x ≠ 0 := by rintro rfl; exact h (iterate_fixed Dq_zero _)
  exact dense_of_scale hx fun c hc hd =>
    by rw [scale hd,scale hd,h',mul_zero]; exact ⟨mul_ne_zero hc h,rfl⟩

end ArithmeticDerivative.RationalDynamics
