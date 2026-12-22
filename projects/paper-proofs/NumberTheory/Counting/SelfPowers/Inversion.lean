module

public import NumberTheory.Counting.SelfPowers.Tilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharp logarithmic count of products of prime self-powers

Write K² = 4 ζ(2). The upper estimate takes the minimizing parameter K.
For the lower estimate choose c = K+h just to its right, so the dominant
terms lie below N. The shifted parameters c±h suppress both tails.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.SelfPowers

open Real Filter Topology Rankin

private theorem corrected_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N => (logPartition c N - log 3) / volume N) atTop (𝓝 (4*zetaTwo/c)) := by
  simpa only [sub_zero,Pi.sub_apply,sub_div] using
    (partition_limit hc).sub ((tendsto_const_nhds (x := log 3)).div_atTop volume_top)

private theorem negligible {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (ha : a + 4*zetaTwo/b < 4*zetaTwo/c) :
    ∀ᶠ N in atTop, a*volume N + logPartition b N < logPartition c N - log 3 := by
  filter_upwards [volume_top.eventually (eventually_gt_atTop 0),
    ((partition_limit hb).const_add a).eventually_lt (corrected_limit hc) ha] with N hv h
  rw [← div_lt_div_iff_of_pos_right hv,add_div,mul_div_cancel_right₀ _ hv.ne']
  exact h

private theorem choose_shift {K r : ℝ} (hK : 0 < K) (hr : r < 2*K) :
    ∃ c h d : ℝ, 0 < h ∧ h < c ∧ r - d*c < K^2/c ∧
      d*h + K^2/(c+h) < K^2/c ∧ -h + K^2/(c-h) < K^2/c := by
  have ht : Tendsto (fun h : ℝ => K^2/(K+3*h) + K^2/(K+h)) (𝓝 0) (𝓝 (2*K)) := by
    have hi : Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0) := tendsto_id
    have h' := ((tendsto_const_nhds (x := K^2)).div ((hi.const_mul 3).const_add K)
      (by simpa using hK.ne')).add
      ((tendsto_const_nhds (x := K^2)).div (hi.const_add K) (by simpa using hK.ne'))
    simpa only [Pi.div_apply,Pi.add_apply,mul_zero,add_zero,
      show K^2/K = K by field_simp,← two_mul] using h'
  have hh0 : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,hu⟩ := (hh0.and ((ht.mono_left nhdsWithin_le_nhds).eventually_const_lt hr)).exists
  let c := K+h
  let d := K^2 / (c * (c+2*h))
  have hc : h < c := lt_add_of_pos_left _ hK
  have hc' := hh.trans hc
  refine ⟨c,h,d,hh,hc,?_,?_,?_⟩
  · have he : d*c = K^2 / (K+3*h) := by
      unfold d c
      field_simp
      ring
    rw [he]
    exact sub_lt_iff_lt_add'.mpr hu
  · unfold d
    field_simp
    linarith [sq_pos_of_pos hh]
  · rw [show c-h = K by unfold c; ring]
    unfold c
    field_simp
    linarith [sq_pos_of_pos hh]

theorem count_limit {P : ℕ → Prop} (hp : Removes P id) (hi : Inserts P id) (h1 : P 1) :
    Tendsto (fun N => log (Counting.count P N) / volume N) atTop (𝓝 (4*√zetaTwo)) := by
  let K := 2 * √zetaTwo
  have hz := zetaTwo_pos
  have hK : 0 < K := by unfold K; positivity
  have he : K^2 = 4*zetaTwo := by
    rw [show K = 2 * √zetaTwo from rfl,mul_pow,sq_sqrt hz.le]
    norm_num
  rw [show 4*√zetaTwo = 2*K by unfold K; ring,tendsto_order]
  have hn := eventually_gt_atTop (0:ℕ)
  have hw := weight_top.eventually (eventually_gt_atTop 0)
  have hv := volume_top.eventually (eventually_gt_atTop 0)
  have hl := log_top.eventually (eventually_gt_atTop 1)
  constructor
  · intro r hr
    obtain ⟨c,h,d,hh,hu,hr',hlow,hhigh⟩ := choose_shift hK hr
    rw [he] at hr' hlow hhigh
    have hc := hh.trans hu
    filter_upwards [hn,hw,hv,hl,negligible (add_pos hc hh) hc hlow,
      negligible (sub_pos.mpr hu) hc hhigh,(corrected_limit hc).eventually_const_lt hr']
      with N hn hw hv hl hL hH hr
    have hmid := ((log_count_lower hp hi h1 hc hh hu d hn hw hl).resolve_left
      (not_le.mpr hL)).resolve_right (not_le.mpr hH)
    rw [lt_div_iff₀ hv] at hr ⊢
    linarith only [hr,hmid]
  · intro r hr
    have he' : K + 4*zetaTwo/K = 2*K := by rw [← he]; field_simp; ring
    filter_upwards [hn,hw,hv,hl,((partition_limit hK).const_add K).eventually_lt_const
      (he'.trans_lt hr)] with N hn hw hv hl h
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (log_count_upper hp h1 hK hn hw hl) hv.le) ?_
    rwa [add_div,mul_div_cancel_right₀ K hv.ne']

end NumberTheory.Counting.SelfPowers
