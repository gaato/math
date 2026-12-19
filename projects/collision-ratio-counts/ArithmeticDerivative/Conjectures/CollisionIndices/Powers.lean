module

public import ArithmeticDerivative.Conjectures.CollisionIndices.Exact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharp inverse-index scale

At tolerance H/n, with H = 1/log 4, the full rate interval can be
approximated exactly at n = 4 and the powers of two from 16 onwards.
Even the top rate by itself forces n to be a power of two. A single
exception at n = 8 distinguishes these two assertions.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real Filter Topology

variable {n m K c k : ℕ} {ε : ℝ}

/-- A purely geometric lower bound, valid independently of the modulus. -/
theorem floor_lt (g : RateHit rule m K topRate ε n c) :
    topRate / ((n:ℝ)+1) < ε := by
  have hn : 0 < n := by have := g.index; omega
  have hd := decline_nonneg.mpr (drop_nonneg g.gap (Int.natCast_inj.mp g.equal))
  have h₁ := mul_lt_mul_of_pos_left (top_test g) (by positivity : 0 < (n:ℝ)+1)
  have h₂ := (slope_le_log hn).trans (mul_le_mul_of_nonneg_left (log_pair hn) topRate_pos.le)
  have hz := add_pos_of_nonneg_of_pos (mul_nonneg hd log_four_pos.le)
    (log_pos (show (1:ℝ) < ↑(n+1) by exact_mod_cast (show 1 < n+1 by omega)))
  rw [div_lt_iff₀ (by positivity)]
  apply (mul_lt_mul_iff_left₀ hz).mp
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) n),
    slope_identity hn, congrArg (fun z => z*(n:ℝ)*decline n) topRate_log]

theorem loss_inverse (hn : 1 < n) (hd : 0 ≤ decline n) :
    loss n < topRate / n ↔
      ((n:ℝ)-1) * topRate * log ↑(n+1) + slope rule (n+1) < n * slope rule n := by
  have hl := log_pos (show (1:ℝ) < ↑(n+1) by exact_mod_cast (show 1 < n+1 by omega))
  have hz := add_pos_of_nonneg_of_pos (mul_nonneg hd log_four_pos.le) hl
  have hn' := show (0:ℝ) < n by positivity
  rw [loss,sub_div' hz.ne']
  rw [div_lt_div_iff₀ hz hn']
  constructor <;> intro h <;>
    linarith only [h,slope_identity (show 0 < n by omega),
      congrArg (fun z => z*((n:ℝ)-1)*decline n) topRate_log]

private theorem log_bound (hn : 1 < n) : 2 * log n ≤ n * log 3 := by
  have h : n^2 ≤ 3^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 3]
      have hn' : 2 ≤ n := hn
      nlinarith [Nat.mul_le_mul_left n hn']
  have hl := log_le_log (by positivity : (0:ℝ) < (n:ℝ)^2)
    (by exact_mod_cast h : (n:ℝ)^2 ≤ (3:ℝ)^n)
  rwa [log_pow,log_pow,Nat.cast_ofNat] at hl

/-- A nontrivial odd factor contributes a fixed loss to the slope. -/
theorem power_of_loss (hn : 1 < n) (hd : 0 ≤ decline n) (he : loss n < topRate/n) :
    ∃ k : ℕ, n = 2^k := by
  obtain ⟨k,t,ho,ht⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  by_cases ht₁ : t = 1
  · exact ⟨k,by simpa [ht₁] using ht⟩
  have hop := ho.not_two_dvd_nat
  have ht₃ : 3 ≤ t := by omega
  have ht₀ : 0 < t := by omega
  have h := odd_slope ordinary_rule (fun p hp => by rw [D_prime hp]; rfl) t hop
  change 3 * log 3 * slope rule t ≤ _ at h
  rw [log_three_cube] at h
  have hodd : 7 * slope rule t ≤ 3 * topRate * log t := by
    apply (mul_le_mul_iff_left₀ log_four_pos).mp
    linarith only [h,mul_le_mul_of_nonneg_right log27_bound (slope_nonneg t),
      congrArg (fun z => z*log t) topRate_log]
  have hcost : 7 * slope rule n + 4 * topRate * log 3 ≤ 7 * topRate * log n := by
    rw [ht,ordinary_rule.slope_mul (by positivity) ht₀,Nat.cast_mul,
      log_mul (by positivity) (by positivity)]
    have hlog := log_le_log (by norm_num : (0:ℝ) < 3) (by exact_mod_cast ht₃ : (3:ℝ) ≤ t)
    linarith only [slope_le_log (by positivity : 0 < 2^k),hodd,
      mul_le_mul_of_nonneg_left hlog topRate_pos.le]
  have hnext := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (log_pair (by omega : 0 < n)) topRate_pos.le)
    (sub_nonneg.mpr (show (1:ℝ) ≤ n by exact_mod_cast hn.le))
  exfalso
  linarith only [(loss_inverse hn hd).mp he,hnext,slope_nonneg (n+1),
    mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left (log_bound hn) topRate_pos.le,
    mul_nonneg topRate_pos.le (log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn.le))]

theorem inverse_top_power (g : RateHit rule m K topRate (topRate/n) n c) :
    ∃ k : ℕ, 2 ≤ k ∧ n = 2^k := by
  have hn : 1 < n := by have := g.index; omega
  have hd := decline_nonneg.mpr (drop_nonneg g.gap (Int.natCast_inj.mp g.equal))
  have hl := loss_lt g
  obtain ⟨k,rfl⟩ := power_of_loss hn hd hl
  refine ⟨k,?_,rfl⟩
  by_contra! ht
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · simp at hn
  have h := (loss_inverse hn hd).mp hl
  norm_num [slope,rule,show D 2 = 1 by decide +kernel,show D 3 = 1 by decide +kernel] at h
  linarith only [h,mul_le_mul_of_nonneg_left log27_bound topRate_pos.le,
    congrArg (fun z => topRate*z) log_three_cube,topRate_log]

theorem two_power_slope (k : ℕ) :
    slope rule (2^k) = topRate * log ↑((2:ℕ)^k) := by
  rw [ordinary_rule.slope_pow (by decide),slope,D_prime Nat.prime_two,Int.cast_natCast,
    Nat.cast_one,Nat.cast_pow,log_pow,Nat.cast_ofNat]
  have h := topRate_log
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat] at h
  linarith only [congrArg (fun z => (k:ℝ)*z) h]

private theorem power_drop (hk : 4 ≤ k) : 0 < decline (2^k) := by
  rw [decline_eq]
  exact_mod_cast ordinary_power_drop ordinary_rule (fun p hp => by rw [D_prime hp]; rfl) hk

theorem log_increment (hn : 1 < n) : (n:ℝ) * (log ↑(n+1) - log n) ≤ 1 := by
  have h := log_le_sub_one_of_pos (by positivity : (0:ℝ) < ↑(n+1) / (n:ℝ))
  rw [log_div (by positivity) (by positivity)] at h
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ (by positivity),Nat.cast_succ] at hh
  rw [Nat.cast_succ]
  linarith

private theorem large_power_loss (hk : 4 ≤ k) : loss (2^k) < topRate / ↑((2:ℕ)^k) := by
  let n := 2^k
  have hn : 16 ≤ n := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hn' : 1 < n := by omega
  have hv : 7 < 4*log ↑(n+1) := by
    have hl := log_le_log (by norm_num : (0:ℝ) < 16)
      (by exact_mod_cast (show 16 ≤ n+1 by omega) : (16:ℝ) ≤ ↑(n+1))
    rw [show (16:ℝ) = 2^4 by norm_num,log_pow,Nat.cast_ofNat] at hl
    have h₂ := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at h₂
    linarith only [hl,h₂]
  have hd : 0 ≤ decline n := (power_drop hk).le
  rw [loss_inverse hn' hd,two_power_slope]
  linarith only [mul_lt_mul_of_pos_left hv topRate_pos,
    odd_bound (show 0 < n by omega) hd,mul_le_mul_of_nonneg_left (log_increment hn') topRate_pos.le]

theorem power_loss (hk : 2 ≤ k) :
    0 < decline (2^k) ∧ loss (2^k) < topRate / ↑((2:ℕ)^k) := by
  rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl|rfl|h
  · have hd : 0 < decline 4 := by
      norm_num [decline,show D 4 = 4 by decide +kernel,show D 5 = 1 by decide +kernel]
    refine ⟨hd,(loss_inverse (by decide : 1 < 4) hd.le).mpr ?_⟩
    have hlog := log_le_log (by norm_num : (0:ℝ) < 5^5) (by norm_num : (5:ℝ)^5 ≤ 4^6)
    rw [log_pow,log_pow] at hlog
    norm_num at hlog
    norm_num [slope,rule,show D 4 = 4 by decide +kernel,show D 5 = 1 by decide +kernel]
    linarith only [mul_le_mul_of_nonneg_left hlog topRate_pos.le,topRate_log]
  · have hd : 0 < decline 8 := by rw [decline_eight]; norm_num
    refine ⟨hd,(loss_inverse (by decide : 1 < 8) hd.le).mpr ?_⟩
    have hlog := log_le_log (by norm_num : (0:ℝ) < 9^5) (by norm_num : (9:ℝ)^5 ≤ 4^8)
    rw [log_pow,log_pow] at hlog
    norm_num at hlog
    norm_num [slope,rule,show D 8 = 12 by decide +kernel,show D 9 = 6 by decide +kernel]
    linarith only [mul_le_mul_of_nonneg_left hlog topRate_pos.le,topRate_log]
  exact ⟨power_drop h,large_power_loss h⟩

private theorem power_value (hk : 2 ≤ k) (hn : K+1 < 2^k) :
    (K:ℝ) < decline (2^k) + slope rule (2^k+1) := by
  rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl|rfl|h
  · have hK : (K:ℝ) < 3 := by exact_mod_cast (show K < 3 by omega)
    change _ < decline 4 + slope rule (4+1)
    have hd : decline 4 = 3 := by
      norm_num [decline,show D 4 = 4 by decide +kernel,show D 5 = 1 by decide +kernel]
    linarith only [hK,hd,slope_nonneg (4+1)]
  · have hK : (K:ℝ) ≤ 6 := by exact_mod_cast (show K ≤ 6 by omega)
    change _ < decline 8 + slope rule (8+1)
    linarith only [hK,decline_eight,slope_nine]
  let n := 2^k
  have hn₀ : 16 ≤ n := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have hn' : 0 < n := by omega
  have hl : 2 * log 4 ≤ log n := by
    rw [← show log ((4:ℝ)^2) = 2*log 4 by rw [log_pow,Nat.cast_ofNat]]
    exact log_le_log (by norm_num) (by exact_mod_cast hn₀)
  have hu : 3 * log ↑(n+1) ≤ 3 * log n + log 4 := by
    have hv := log_le_log (by positivity : (0:ℝ) < ↑(n+1))
      (show (↑(n+1):ℝ) ≤ (n:ℝ) * (4/3) by
        have hn₁ : 16 ≤ (n:ℝ) := by exact_mod_cast hn₀
        rw [Nat.cast_succ]; linarith)
    rw [log_mul (by positivity) (by norm_num)] at hv
    have ht := log_le_log (by norm_num : (0:ℝ) < (4/3)^3) (by norm_num : (4/3:ℝ)^3 ≤ 4)
    rw [log_pow,Nat.cast_ofNat] at ht
    linarith
  have hd := (power_loss hk).1
  have hs : 1 + slope rule (n+1) ≤ slope rule n := by
    rw [two_power_slope]
    linarith only [odd_bound hn' hd.le, mul_le_mul_of_nonneg_left hl topRate_pos.le,
      mul_le_mul_of_nonneg_left hu topRate_pos.le,topRate_log]
  have hK : (K:ℝ) < n := by exact_mod_cast (show K < n by unfold n; omega)
  linarith only [hK,slope_identity hn',mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]

/-- Precision H/n at the top alone selects all powers of two from 4. -/
theorem inverse_top (n K : ℕ) :
    (∃ c : ℕ, RateHit rule 1 K topRate (topRate/n) n c) ↔
      K+1 < n ∧ ∃ k : ℕ, 2 ≤ k ∧ n = 2^k := by
  constructor
  · exact fun ⟨_,g⟩ => ⟨g.index,inverse_top_power g⟩
  rintro ⟨hn,k,hk,rfl⟩
  obtain ⟨hd,hl⟩ := power_loss hk
  obtain ⟨d,hh⟩ := Nat.exists_eq_add_of_le (decline_nonneg.mp hd.le)
  have hde : decline (2^k) = d := by rw [decline,hh,Nat.cast_add,add_sub_cancel_left]
  exact ⟨_,least_hits_top hn hde (power_value hk hn) hl⟩

/-- The exact inverse-index classification. The bound K is arbitrary
and has no effect beyond the index condition in RateHit. -/
theorem inverse_iff (n K : ℕ) :
    Covers 1 K (topRate/n) n ↔ K+1 < n ∧ (n = 4 ∨ ∃ k : ℕ, 4 ≤ k ∧ n = 2^k) := by
  constructor
  · intro h
    obtain ⟨hn,k,hk,rfl⟩ := (inverse_top n K).mp (h topRate ⟨topRate_pos.le,le_rfl⟩)
    refine ⟨hn,?_⟩
    rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl|rfl|hk'
    · exact Or.inl rfl
    · change Covers 1 K (topRate/↑(8:ℕ)) 8 at h
      rw [Nat.cast_ofNat] at h
      exact False.elim ((not_lt_of_ge exception_gt.le) h.exception_lt)
    exact Or.inr ⟨k,hk',rfl⟩
  rintro ⟨hn,ht⟩
  obtain ⟨k,hk,rfl,hne⟩ : ∃ k : ℕ, 2 ≤ k ∧ n = 2^k ∧ n ≠ 8 := by
    rcases ht with rfl|⟨k,hk,rfl⟩
    · exact ⟨2,le_rfl,rfl,by decide⟩
    exact ⟨k,by omega,rfl,(Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 3 < k)).ne'⟩
  obtain ⟨hd,hl⟩ := power_loss hk
  exact (optimal hd).mpr ⟨hn,power_value hk hn,hl,fun h => (hne h).elim⟩

/-- Both extremes can be hit at n = 8 and tolerance H/8, but a target
strictly between them cannot. -/
theorem eight :
    (∃ c : ℕ, RateHit rule 1 0 0 (topRate/8) 8 c) ∧
    (∃ c : ℕ, RateHit rule 1 0 topRate (topRate/8) 8 c) ∧ ¬ Covers 1 0 (topRate/8) 8 := by
  have ht := topRate_pos
  refine ⟨zero_of_free one_pos (by decide) (by positivity) ?_ ?_,?_,
    fun h => (not_lt_of_ge exception_gt.le) h.exception_lt⟩
  · rw [decline_eight,slope_nine]; norm_num
  · rw [decline_eight,required_one]; norm_num
  simpa using (inverse_top 8 0).mpr ⟨by decide,3,by decide,rfl⟩

/-- At the inverse-index scale there are arbitrarily late successes
if and only if the leading constant is at least H. -/
theorem inverse_frequently (K : ℕ) (a : ℝ) :
    (∃ᶠ n : ℕ in atTop, Covers 1 K (a/n) n) ↔ topRate ≤ a := by
  constructor
  · intro h
    by_contra! ha
    obtain ⟨N,hN⟩ := exists_nat_gt (a / (topRate-a))
    rw [div_lt_iff₀ (sub_pos.mpr ha)] at hN
    obtain ⟨n,hn,hn'⟩ := (h.and_eventually (eventually_ge_atTop N)).exists
    obtain ⟨c,g⟩ := hn topRate ⟨topRate_pos.le,le_rfl⟩
    have hn₀ : 0 < n := by have := g.index; omega
    have hf := floor_lt g
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hf
    linarith only [hf,hN,mul_le_mul_of_nonneg_right (by exact_mod_cast hn' : (N:ℝ) ≤ n)
      (sub_nonneg.mpr ha.le)]
  intro h
  rw [frequently_atTop]
  intro N
  let k := max 4 (max N (K+1))
  have hk : 4 ≤ k := le_max_left _ _
  have hlarge : max N (K+1) < 2^k := (le_max_right _ _).trans_lt (show k < 2^k from Nat.lt_two_pow_self)
  refine ⟨2^k,(le_max_left _ _).trans hlarge.le,?_⟩
  exact ((inverse_iff _ _).mpr ⟨(le_max_right _ _).trans_lt hlarge,Or.inr ⟨k,hk,rfl⟩⟩).mono
    (div_le_div_of_nonneg_right h (by positivity))

end ArithmeticDerivative.Collision.Ordinary
