module

public import ArithmeticDerivative.Conjectures.CollisionScales
public import ArithmeticDerivative.Conjectures.CollisionEdge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaps after cancellation of the common factor

If log((b-a)/gcd(a,b)) is negligible on the log log b scale, the
same regions are necessary as for consecutive reduced inputs.
The original constructions, with reduced gap one, suffice for attainment.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real Filter Topology Edge

def reducedGap (a b : ℕ) : ℕ := (b-a) / a.gcd b

/-- The loss in the pointwise product bound is at most the normalized
logarithm of the reduced gap times the maximal rate. -/
theorem Edge.reduced_product_le {a b : ℕ} (ha : 0 < a) (hab : a < b) (he : D a = D b)
    (hl : 1 ≤ log (log b)) :
    rate rule b * relativeScale a b ≤
      topRate + topRate * (log (reducedGap a b) / log (log b)) := by
  let g := a.gcd b
  let k := reducedGap a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hgap : g*k = b-a :=
    Nat.mul_div_cancel' (Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b))
  have hk : 0 < k := Nat.pos_of_mul_pos_left (hgap.symm ▸ Nat.sub_pos_of_lt hab : 0 < g*k)
  obtain ⟨n,hn⟩ := (show g ∣ a from Nat.gcd_dvd_left a b)
  have hn' : 0 < n := Nat.pos_of_mul_pos_left (hn ▸ ha : 0 < g*n)
  have hb : b = g*(n+k) := by rw [mul_add,← hn,hgap]; omega
  have hll : 0 < log (log b) := by linarith
  rw [product (by omega),div_le_iff₀ hll,add_mul,mul_assoc topRate (_ / _) _,div_mul_cancel₀ _ hll.ne']
  rcases le_or_gt (n:ℝ) (k * log b) with hs | hs
  · have hb' : 0 < log b := log_pos (by exact_mod_cast (show 1 < b by omega))
    have hd := separation ha hab he
    rw [hd,show slope rule a = slope rule g + slope rule n by
      rw [hn,ordinary_rule.slope_mul hg hn'],
      show slope rule b = slope rule g + slope rule (n+k) by
        rw [hb,ordinary_rule.slope_mul hg (by omega)]]
    have hu := (slope_le_log hn').trans
      (mul_le_mul_of_nonneg_left (log_le_log (by positivity) hs) topRate_pos.le)
    rw [log_mul (by positivity) hb'.ne'] at hu
    linarith only [hu,slope_nonneg (n+k)]
  · have hu : (↑(b-a : ℕ) : ℝ) / a = (k:ℝ) / n := by
      rw [← hgap,hn,Nat.cast_mul,Nat.cast_mul]
      field_simp
    rw [hu,div_mul_eq_mul_div]
    refine le_trans (b := topRate) ((div_le_iff₀ (by positivity)).mpr ?_) ?_
    · linarith only [mul_le_mul_of_nonneg_left (slope_le_log (ha.trans hab))
        (Nat.cast_nonneg (α := ℝ) k),mul_le_mul_of_nonneg_left hs.le topRate_pos.le]
    linarith only [le_mul_of_one_le_right topRate_pos.le hl,
      mul_nonneg topRate_pos.le (log_natCast_nonneg k)]

/-- Admissibility with a small reduced gap. The prescribed multiples,
output divisibility and output growth requirements are unchanged. -/
structure ReducedSequence (m : ℕ → ℕ) (r : ℝ) (a b : ℕ → ℕ) : Prop where
  pairs : ∀ i, 1 < a i ∧ a i < b i ∧ D (a i) = D (b i)
  multiple : ∀ i, m i ∣ b i-a i
  divides : ∀ i, b i-a i ∣ D (a i)
  growing : Tendsto a atTop atTop
  close : Tendsto (fun i => (b i:ℝ) / a i) atTop (𝓝 1)
  unbounded : Tendsto (fun i => slope rule (b i)) atTop atTop
  left : Tendsto (fun i => rate rule (a i)) atTop (𝓝 r)
  right : Tendsto (fun i => rate rule (b i)) atTop (𝓝 r)
  small : Tendsto (fun i => log (reducedGap (a i) (b i)) / log (log (b i))) atTop (𝓝 0)

variable {a b m : ℕ → ℕ} {r τ x y : ℝ}

theorem ReducedSequence.of_rate (s : RateSequence rule m r a b) : ReducedSequence m r a b := by
  obtain ⟨hp,hg,hc,hu,hl,hr⟩ := s
  refine ⟨?_,fun i => (hp i).2.2.1,?_,hg,hc,?_,hl,hr,?_⟩
  · intro i
    obtain ⟨ha,hb,_,_,_,he⟩ := hp i
    exact ⟨ha,hb,by exact_mod_cast he⟩
  · intro i
    exact_mod_cast (hp i).2.2.2.2.1
  · refine hu.congr fun i => ?_
    obtain ⟨_,_,_,_,_,he⟩ := hp i
    simp only [slope,he,rule,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  refine tendsto_const_nhds.congr fun i => ?_
  obtain ⟨_,hab,_,he,_⟩ := hp i
  simp [reducedGap,he,Nat.div_self (Nat.sub_pos_of_lt hab)]

theorem ReducedSequence.product_bound (s : ReducedSequence m r a b)
    (ht : Tendsto (fun i => rate rule (b i) * relativeScale (a i) (b i)) atTop (𝓝 τ)) :
    τ ≤ topRate := by
  have hb := tendsto_atTop_mono (fun i => (s.pairs i).2.1.le) s.growing
  have upper := (s.small.const_mul topRate).const_add topRate
  rw [mul_zero,add_zero] at upper
  apply le_of_tendsto_of_tendsto ht upper
  filter_upwards [(loglog_top hb).eventually (eventually_ge_atTop 1)] with i h
  obtain ⟨ha,hab,he⟩ := s.pairs i
  exact reduced_product_le (zero_lt_one.trans ha) hab he h

/-- The scale region needs no height estimate, also for varying reduced gaps. -/
theorem reduced_relative_iff (hm : ∀ i, 0 < m i) (r τ : ℝ) :
    (∃ a b, ReducedSequence m r a b ∧
      Tendsto (fun i => relativeScale (a i) (b i)) atTop (𝓝 τ)) ↔
      0 ≤ r ∧ r ≤ topRate ∧ 0 ≤ τ ∧ r * τ ≤ topRate := by
  constructor
  · rintro ⟨a,b,s,ht⟩
    have hb := tendsto_atTop_mono (fun i => (s.pairs i).2.1.le) s.growing
    have hi : r ∈ Set.Icc 0 topRate := by
      refine isClosed_Icc.mem_of_tendsto s.left (Eventually.of_forall fun i => ?_)
      rw [← spectrum_eq]
      exact ordinary_rule.rate_mem (s.pairs i).1
    refine ⟨hi.1,hi.2,ge_of_tendsto ht ?_,s.product_bound (s.right.mul ht)⟩
    filter_upwards [(loglog_top hb).eventually (eventually_ge_atTop 0)] with i hl
    exact div_nonneg (mul_nonneg (by positivity) (log_natCast_nonneg _)) hl
  intro h
  obtain ⟨a,b,s,ht⟩ := (relative_iff hm r τ).mpr h
  exact ⟨a,b,.of_rate s,ht⟩

/-- The joint loss region is unchanged. The height input is used
only for the supporting line, never for the constructions. -/
theorem reduced_edge_iff (budget : Height.PairBudget) (hm : ∀ i, 0 < m i) (x y : ℝ) :
    (∃ a b, ReducedSequence m topRate a b ∧
      Tendsto (fun i => secondRate (a i)) atTop (𝓝 x) ∧
      Tendsto (fun i => secondRate (b i)) atTop (𝓝 y)) ↔ EdgeRegion x y := by
  constructor
  · rintro ⟨a,b,s,hl,hr⟩
    have hp (i) : 0 < a i ∧ a i < b i ∧ D (a i) = D (b i) :=
      ⟨zero_lt_one.trans (s.pairs i).1,(s.pairs i).2⟩
    have hb := tendsto_atTop_mono (fun i => (s.pairs i).2.1.le) s.growing
    have ht := change_loglog s.growing (fun i => ⟨(s.pairs i).1,(s.pairs i).2.1⟩) s.close hl
    refine ⟨?_,s.product_bound (product_limit s.growing s.pairs s.close hl hr),
      supporting_line budget hp hb (fun _ => le_rfl) ht hr⟩
    apply le_of_tendsto_of_tendsto ht hr
    filter_upwards [(loglog_top hb).eventually (eventually_ge_atTop 0)] with i hi
    exact div_le_div_of_nonneg_right (order (hp i).1 (hp i).2.1 (hp i).2.2) hi
  intro h
  obtain ⟨a,b,s,hl,hr⟩ := h.realize hm
  exact ⟨a,b,.of_rate s,hl,hr⟩

end ArithmeticDerivative.Collision.Ordinary
