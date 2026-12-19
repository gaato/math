module

public import ArithmeticDerivative.Conjectures.CollisionIndices.Endpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal log budget up to a bounded additive error

The minimum gap and the target zero give independent lower bounds.
Whenever coverage is possible, the larger of these two bounds is
sufficient up to an additive constant depending only on the modulus.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real Filter

variable {m n c d K : ℕ} {b ε : ℝ}

/-- Lower bound on the worst log gap over all target rates. -/
def logFloor (n : ℕ) (ε : ℝ) : ℝ :=
  max (decline n * log 4) ((decline n + slope rule n)/ε - log n)

theorem CoversWithin.lower (h : CoversWithin m K ε b n) : logFloor n ε ≤ b := by
  obtain ⟨c,g,hb⟩ := h 0 ⟨le_rfl,topRate_pos.le⟩
  have he := (abs_nonneg _).trans_lt g.left
  have hn : 1 < n := by have := g.index; omega
  obtain ⟨_,hc,_,hs,_,_,hl⟩ := (hit_iff hn).mp g
  rw [zero_add] at hl
  refine max_le ((log_min hc hs).trans hb) ?_
  rw [sub_le_iff_le_add,div_le_iff₀ he]
  linarith only [hl,mul_le_mul_of_nonneg_left hb he.le]

theorem CoversWithin.cost (h : CoversWithin m K ε b n) (he : 0 < ε) :
    decline n ≤ topRate * b ∧ decline n < ε * (b + log n) := by
  obtain ⟨c,g,hb⟩ := h 0 ⟨le_rfl,topRate_pos.le⟩
  have hn : 1 < n := by have := g.index; omega
  obtain ⟨_,hc,_,hs,_,_,hl⟩ := (hit_iff hn).mp g
  have hh := (slope_le_log hc).trans (mul_le_mul_of_nonneg_left hb topRate_pos.le)
  exact ⟨hs ▸ hh,by linarith only [hl,slope_nonneg n,mul_le_mul_of_nonneg_left hb he.le]⟩

/-- If even the least gap fails at zero, the two losses together
force a large drop. This is uniform in the tolerance. -/
private theorem needs_large_drop (hn : 16 ≤ n) (hlog : 32 * log 2 ≤ log ↑(n+1))
    (g : RateHit rule m K topRate ε n c)
    (hl : ε * (log c + log n) ≤ decline n + slope rule n) :
    topRate * log ↑(n+1) ≤ 16 * decline n := by
  have hpos : 1 < n := by omega
  obtain ⟨_,hj,_,hs,hK,hu,_⟩ := (hit_iff hpos).mp g
  have hd := (slope_nonneg c).trans_eq hs
  have ht := topRate_pos
  have hv := log_successor_le (show 0 < n by omega)
  have h₁ : (topRate-ε) * (log c + log n) < decline n + slope rule (n+1) := by
    rcases le_total ε topRate with h|h
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (add_le_add_right (log_pair (by omega)) _) (sub_nonneg.mpr h)) hu
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (log_pair_pos hj hpos).le) ((Nat.cast_nonneg K).trans_lt hK)
  have h₂ : 16*(decline n + slope rule n) ≤ 17*(decline n + slope rule (n+1)) := by
    have h := mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (16:ℝ) ≤ n)
      (sub_nonneg.mpr (slope_fall (by omega) hd))
    linarith only [h,slope_identity (show 0 < n by omega)]
  have h₃ := slope_le_log hj
  rw [hs] at h₃
  linarith only [h₁,h₂,h₃,hl,hd,odd_bound (by omega) hd,
    mul_le_mul_of_nonneg_left hv ht.le,mul_le_mul_of_nonneg_left hlog ht.le]

private theorem mesh_room (g : RateHit rule m K topRate ε n c)
    (hv : topRate * log ↑(n+1) ≤ 16 * decline n)
    (hlarge : 8192 ≤ topRate^2 * log ↑(n+1))
    (hd : 8 ≤ decline n) (hd' : 8*log 4 ≤ decline n) :
    logFloor n ε + 1 ≤ (decline n)^2 / 4 := by
  have hn : 1 < n := by have := g.index; omega
  have he := (abs_nonneg _).trans_lt g.left
  have hpos : 0 < decline n := by linarith
  have h := odd_cost g
  have ht := topRate_pos
  have h₁ : 136 ≤ ε * decline n := by
    linarith only [mul_lt_mul_of_pos_left h ht,hlarge,
      mul_le_mul_of_nonneg_left hv he.le,
      congrArg (fun z => z * ε * decline n) topRate_log]
  have h₂ : decline n + slope rule n ≤ 17 * decline n := by
    linarith only [hv,slope_le_log (show 0 < n by omega),
      mul_le_mul_of_nonneg_left (log_pair (by omega : 0 < n)) ht.le]
  have h₃ : 1 ≤ (decline n)^2/8 := by
    linarith only [hd,mul_le_mul_of_nonneg_left hd hpos.le]
  refine add_le_add ?_ h₃ |>.trans (by linarith : (decline n)^2/8 + (decline n)^2/8 ≤ _)
  apply max_le
  · linarith only [mul_le_mul_of_nonneg_left hd' hpos.le]
  rw [sub_le_iff_le_add,div_le_iff₀ he]
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hpos.le,
    mul_nonneg he.le (log_nonneg (by exact_mod_cast hn.le : (1:ℝ) ≤ n))]

/-- If the top rate can be approximated, it can be approximated by the
least allowed gap. This gap lies within a fixed additive log distance
of the unconstrained optimum, regardless of the drop. -/
theorem cheapest_top (hm : 0 < m) (g : RateHit rule m K topRate ε n c) :
    ∃ a : ℕ, RateHit rule m K topRate ε n a ∧
      log a ≤ decline n * log 4 + log (stableMod m) := by
  have hn : 1 < n := by have := g.index; omega
  obtain ⟨hi,hc,hmc,hs,hK,hu,_⟩ := (hit_iff hn).mp g
  obtain ⟨d,hh⟩ := Nat.exists_eq_add_of_le
    (decline_nonneg.mp ((slope_nonneg c).trans_eq hs))
  have hde : decline n = d := by rw [decline,hh,Nat.cast_add,add_sub_cancel_left]
  have hd := ((multiple_iff hm hc).mp ⟨hmc,hs.trans hde⟩).1
  have ht := minimum_multiple hm hd
  obtain ⟨ha,hma,hsa⟩ := ht.1
  have hac := ht.2 (show 0 < c ∧ m ∣ c ∧ slope rule c = d from ⟨hc,hmc,hs.trans hde⟩)
  refine ⟨_,hit_top hi ha hma (hsa.trans hde.symm) hK ((abs_nonneg _).trans_lt g.left) ?_,?_⟩
  · rcases le_total ε topRate with h|h
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _)
        (sub_nonneg.mpr h)) hu
      exact log_le_log (by positivity) (by exact_mod_cast hac)
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (log_pair_pos ha (by omega)).le) ((Nat.cast_nonneg K).trans_lt hK)
  have := stableMod_pos m
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),log_four_pow,hde,add_comm]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d (required m))
    log_four_pos.le) _

/-- When the requested accuracy is possible, the optimal worst log gap
is logFloor n ε + O_m(1), uniformly in the accuracy and in K. -/
theorem near_optimal (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (K : ℕ) (ε : ℝ), Covers m K ε n →
      CoversWithin m K ε (logFloor n ε + C) n := by
  obtain ⟨B,hB,hmesh⟩ := multiple_mesh hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp hmesh
  let C := max (log (stableMod m)) (1+B)
  have hC : 0 ≤ C := (by positivity : (0:ℝ) ≤ 1+B).trans (le_max_right _ _)
  have hv : Tendsto (fun n : ℕ => log ↑(n+1)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ht := hv.const_mul_atTop topRate_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [endpoints_within hm, eventually_ge_atTop 16,
    hv.eventually (eventually_ge_atTop (32*log 2)),
    ht.eventually (eventually_ge_atTop (16*(N:ℝ))),
    ht.eventually (eventually_ge_atTop (16*8)),ht.eventually (eventually_ge_atTop (16*8*log 4)),
    (hv.const_mul_atTop (pow_pos topRate_pos 2)).eventually (eventually_ge_atTop 8192)]
    with n hall hn hlog h₁ h₂ h₃ h₄ K ε h
  obtain ⟨c,g⟩ := h topRate ⟨topRate_pos.le,le_rfl⟩
  obtain ⟨a,ga,ha⟩ := cheapest_top hm g
  have hb := ha.trans (add_le_add (le_max_left _ _) (le_max_left _ (1+B)) :
    decline n * log 4 + log (stableMod m) ≤ logFloor n ε + C)
  refine (hall K ε _).mpr ⟨?_,⟨a,ga,hb⟩⟩
  have he := (abs_nonneg _).trans_lt ga.left
  obtain ⟨hi,ha',hma,hsa,hK,_,_⟩ := (hit_iff (by omega)).mp ga
  rcases lt_or_ge (decline n + slope rule n) (ε * (log a + log n)) with hl|hl
  · exact ⟨a,hit_zero hi ha' hma hsa hK he hl,hb⟩
  have hd := needs_large_drop hn hlog ga hl
  have hu := mesh_room ga hd h₄ (by linarith only [hd,h₂]) (by linarith only [hd,h₃])
  obtain ⟨d,hh⟩ := Nat.exists_eq_add_of_le (decline_nonneg.mp h.nonneg)
  have hde : decline n = d := by rw [decline,hh,Nat.cast_add,add_sub_cancel_left]
  have hd' : (N:ℝ) ≤ decline n := by linarith only [h₁,hd]
  have hy : decline n * log 4 ≤ logFloor n ε + 1 :=
    (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨j,hj,hmj,hsj,hlo,hhi⟩ := hN d (by rw [hde] at hd'; exact_mod_cast hd')
    (logFloor n ε + 1) (hde ▸ hy) (hde ▸ hu)
  refine ⟨j,hit_zero hi hj hmj (hsj.trans hde.symm) hK he ?_,?_⟩
  · have hr : (decline n + slope rule n)/ε - log n ≤ logFloor n ε := le_max_right _ _
    rw [mul_comm,← div_lt_iff₀ he]
    linarith only [hlo,hr]
  linarith only [hhi,show 1+B ≤ C from le_max_right _ _]

end ArithmeticDerivative.Collision.Ordinary
