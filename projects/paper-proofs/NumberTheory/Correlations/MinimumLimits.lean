module

public import NumberTheory.Correlations.ClusterSpacing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Subsequence limits at a moving cutoff

Scaling by the search bound M gives a different question from scaling
each pair by its larger shift. The minimum can fall in a single step,
but after scaling it can only rise by a factor tending to one.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations

open Filter Topology

def powerSpacings (M : ℕ) : Set ℝ :=
  {z | ∃ a b : ℕ, IsPrimePow a ∧ IsPrimePow b ∧ a < b ∧ b ≤ M ∧
    z = |coefficient a - coefficient b|}

/-- The minimum scaled by the cutoff, for M ≥ 3. -/
def scaledMinimum (M : ℕ) : ℝ := (M:ℝ)^4 * sInf (powerSpacings M)

/-- Consecutiveness is not required. -/
def RecurringGap (d : ℕ) : Prop := 0 < d ∧ ∃ᶠ p : ℕ in atTop, p.Prime ∧ (p+d).Prime

private theorem inhabited_spacings {M : ℕ} (h : 3 ≤ M) : (powerSpacings M).Nonempty :=
  ⟨_,2,3,prime_shift_power Nat.prime_two,prime_shift_power Nat.prime_three,by decide,h,rfl⟩

private theorem nonneg_spacings (M : ℕ) : ∀ z ∈ powerSpacings M, 0 ≤ z := by
  rintro _ ⟨_,_,_,_,_,_,rfl⟩
  exact abs_nonneg _

private theorem minimum_nonneg : IsBoundedUnder (· ≥ ·) atTop scaledMinimum :=
  isBoundedUnder_of_eventually_ge (.of_forall fun M =>
    mul_nonneg (pow_nonneg (Nat.cast_nonneg M) 4) (Real.sInf_nonneg (nonneg_spacings M)))

private theorem minimum_lt_iff {M : ℕ} (hm : 3 ≤ M) (B : ℝ) :
    scaledMinimum M < B ↔ ∃ a b : ℕ, IsPrimePow a ∧ IsPrimePow b ∧
      a < b ∧ b ≤ M ∧ (M:ℝ)^4 * |coefficient a - coefficient b| < B := by
  have hp : 0 < (M:ℝ)^4 := pow_pos (by exact_mod_cast (show 0 < M by omega)) _
  unfold scaledMinimum
  rw [← lt_div_iff₀' hp,csInf_lt_iff ⟨0,nonneg_spacings M⟩ (inhabited_spacings hm)]
  constructor
  · rintro ⟨_,⟨a,b,ha,hb,hab,hM,rfl⟩,hs⟩
    exact ⟨a,b,ha,hb,hab,hM,(lt_div_iff₀' hp).mp hs⟩
  · rintro ⟨a,b,ha,hb,hab,hM,hs⟩
    exact ⟨_,⟨a,b,ha,hb,hab,hM,rfl⟩,(lt_div_iff₀' hp).mpr hs⟩

private theorem frequently_small (B : ℝ) :
    (∃ᶠ M in atTop, scaledMinimum M < B) ↔ ClosePowers B := by
  apply frequently_congr
  filter_upwards [eventually_ge_atTop 3] with M hm
  exact minimum_lt_iff hm B

private theorem minimum_lower {d : ℕ} (hmin : ∀ e, RecurringGap e → d ≤ e) :
    ∀ᶠ M in atTop, 3*(d:ℝ) ≤ scaledMinimum M := by
  simp only [← not_lt, ← not_frequently]
  intro h
  obtain ⟨e,he,hlt,hg⟩ := (close_iff_prime_gaps _).mp ((frequently_small _).mp h)
  exact hlt.not_ge (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hmin e ⟨he,hg⟩)) (by norm_num))

/-- One recurring gap suffices here. No uniform bound in intervals is needed. -/
theorem minimum_liminf {d : ℕ} (hd : IsLeast {e | RecurringGap e} d) :
    liminf scaledMinimum atTop = 3*(d:ℝ) := by
  have freq (b : ℝ) (h : 3*(d:ℝ) < b) : ∃ᶠ M in atTop, scaledMinimum M < b :=
    (frequently_small _).mpr (close_of_gap hd.1.1 h hd.1.2)
  have hc : IsCoboundedUnder (· ≥ ·) atTop scaledMinimum := by
    refine ⟨3*(d:ℝ)+1,fun b hb => ?_⟩
    obtain ⟨_,hx,hy⟩ := ((freq _ (lt_add_one _)).and_eventually
      (show ∀ᶠ M in atTop, b ≤ scaledMinimum M from hb)).exists
    exact hy.trans hx.le
  exact le_antisymm ((liminf_le_iff hc minimum_nonneg).mpr freq)
    (le_liminf_of_le hc (minimum_lower fun _ h => hd.2 h))

/-- The scaled minimum cannot cross a fixed open interval upwards in one
step at arbitrarily large indices. The argument allows downward jumps. -/
private theorem minimum_step {a b : ℝ} (hab : a < b) :
    ∀ᶠ M in atTop, scaledMinimum M ≤ a → scaledMinimum (M+1) < b := by
  have ht : Tendsto (fun M : ℕ => (1 + 1/(M:ℝ))^4 * a) atTop (𝓝 a) := by
    simpa using (((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).pow 4).mul_const a
  filter_upwards [ht.eventually (gt_mem_nhds hab),eventually_ge_atTop 3] with M hx hM ha
  have hpos : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have mono : sInf (powerSpacings (M+1)) ≤ sInf (powerSpacings M) := by
    apply csInf_le_csInf ⟨0,nonneg_spacings _⟩ (inhabited_spacings hM)
    rintro _ ⟨p,q,hp,hq,hpq,hqM,rfl⟩
    exact ⟨p,q,hp,hq,hpq,hqM.trans (Nat.le_succ _),rfl⟩
  refine lt_of_le_of_lt ?_ hx
  calc
    scaledMinimum (M+1) ≤ (↑(M+1 : ℕ):ℝ)^4 * sInf (powerSpacings M) :=
      mul_le_mul_of_nonneg_left mono (by positivity)
    _ = (1+1/(M:ℝ))^4 * scaledMinimum M := by
      rw [scaledMinimum,← mul_assoc,← mul_pow,add_mul,one_mul,div_mul_cancel₀ _ hpos.ne',
        Nat.cast_add,Nat.cast_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

private theorem cluster_iff {r : ℝ} (h : IsBoundedUnder (· ≤ ·) atTop scaledMinimum) :
    MapClusterPt r atTop scaledMinimum ↔
      r ∈ Set.Icc (liminf scaledMinimum atTop) (limsup scaledMinimum atTop) := by
  have hl := liminf_le_iff (u := scaledMinimum) (x := r) h.isCoboundedUnder_ge minimum_nonneg
  have hu := le_limsup_iff (u := scaledMinimum) (x := r) minimum_nonneg.isCoboundedUnder_le h
  rw [mapClusterPt_iff_frequently,Set.mem_Icc,hl,hu]
  constructor
  · exact fun hr => ⟨fun b hb => hr _ (Iio_mem_nhds hb),fun a ha => hr _ (Ioi_mem_nhds ha)⟩
  rintro ⟨lo,hi⟩ s hs
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  by_contra hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((minimum_step (ha.trans hb)).and (not_frequently.mp hn))
  have low (n : ℕ) (h : N ≤ n) (h' : scaledMinimum n < b) : scaledMinimum n ≤ a :=
    le_of_not_gt fun hx => (hN n h).2 (sub ⟨hx,h'⟩)
  obtain ⟨m,hm,hmb⟩ := frequently_atTop.mp (lo b hb) N
  have stay (n : ℕ) (hn : m ≤ n) : scaledMinimum n ≤ a := by
    induction n, hn using Nat.le_induction with
    | base => exact low m hm hmb
    | succ n hn ih =>
      have hn' := hm.trans hn
      exact low (n+1) (by omega) ((hN n hn').1 ih)
  obtain ⟨n,hn,hn'⟩ := frequently_atTop.mp (hi a ha) m
  exact hn'.not_ge (stay n hn)

theorem PrimeClusters.minimum_limits (h : PrimeClusters) :
    ∃ d, IsLeast {e | RecurringGap e} d ∧ liminf scaledMinimum atTop = 3*(d:ℝ) ∧
      {r | MapClusterPt r atTop scaledMinimum} =
        Set.Icc (3*(d:ℝ)) (limsup scaledMinimum atTop) := by
  classical
  obtain ⟨B,_,hp⟩ := h.minimum
  have below : ∀ᶠ M in atTop, scaledMinimum M < B := by
    filter_upwards [hp,eventually_gt_atTop 0] with M hm hM
    obtain ⟨p,q,ha,hb,hab,hbM,_,hlt,_⟩ := hm
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (csInf_le (s := powerSpacings M) ⟨0,nonneg_spacings M⟩
        ⟨p,q,prime_shift_power ha,prime_shift_power hb,hab,hbM,rfl⟩) (by positivity))
      ((lt_div_iff₀' (by positivity)).mp hlt)
  have bounded := isBoundedUnder_of_eventually_le (below.mono fun _ he => he.le)
  have exists_gap : ∃ d, RecurringGap d := by
    obtain ⟨d,hd,_,hg⟩ := (close_iff_prime_gaps _).mp ((frequently_small _).mp below.frequently)
    exact ⟨d,hd,hg⟩
  have first : IsLeast {e | RecurringGap e} (Nat.find exists_gap) :=
    ⟨Nat.find_spec exists_gap,fun _ hd => Nat.find_min' exists_gap hd⟩
  refine ⟨_,first,minimum_liminf first,?_⟩
  rw [← minimum_liminf first]
  exact Set.ext fun _ => cluster_iff bounded

/-- Six occurs for the moving minimum exactly in the twin-prime case.
This equivalence uses neither the bounded gaps theorem nor prime clusters. -/
theorem minimum_six : MapClusterPt 6 atTop scaledMinimum ↔
    ∃ᶠ p : ℕ in atTop, p.Prime ∧ (p+2).Prime := by
  rw [mapClusterPt_iff_frequently]
  constructor
  · intro h
    exact close_iff_twins.mp ((frequently_small _).mp (h _ (Iio_mem_nhds (by norm_num : (6:ℝ) < 7))))
  intro ht s hs
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  have hf := (frequently_small b).mpr (close_of_gap (by decide : 0 < 2) (by norm_num; exact hb) ht)
  refine (hf.and_eventually (eventually_ge_atTop 3)).mono fun M h => sub ⟨ha.trans_le ?_,h.1⟩
  have hp : 0 < (M:ℝ)^4 := pow_pos (by exact_mod_cast (show 0 < M by omega)) _
  apply (div_le_iff₀' hp).mp
  apply le_csInf (inhabited_spacings h.2)
  rintro _ ⟨p,q,hu,hv,hpq,hM,rfl⟩
  exact power_separation_six hu hv (hpq.le.trans hM) hM hpq.ne

/-- Every sufficiently large cutoff has an endpoint of a prime pair of gap
d in its last fixed positive proportion. No uniformity in r is asserted. -/
def GapNearCutoff (d : ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ M : ℕ in atTop, ∃ p : ℕ,
    p.Prime ∧ (p+d).Prime ∧ p+d ≤ M ∧ r*M < (↑(p+d : ℕ):ℝ)

/-- If no smaller gap recurs, a value below 3d+1 must eventually come
from a pair at distance exactly d. -/
private theorem exact_gap {d : ℕ} (hmin : ∀ e, RecurringGap e → d ≤ e) :
    ∀ᶠ M : ℕ in atTop, ∀ a b : ℕ, IsPrimePow a → IsPrimePow b → a < b → b ≤ M →
      (M:ℝ)^4 * |coefficient a - coefficient b| < 3*(d:ℝ)+1 →
      a.Prime ∧ b.Prime ∧ b = a+d := by
  have avoid : ∀ᶠ p : ℕ in atTop, ∀ e ∈ Finset.range d, ¬ (0 < e ∧ p.Prime ∧ (p+e).Prime) := by
    apply (Finset.range d).eventually_all.mpr
    intro e he
    apply not_frequently.mp
    intro h
    exact (Finset.mem_range.mp he).not_ge
      (hmin e ⟨h.exists.choose_spec.1,h.mono fun _ hx => hx.2⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.mp avoid
  let B := 3*(d:ℝ)+1
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_gt_atTop (8*B)),
    ht.eventually (eventually_gt_atTop (B*(N+(d:ℝ))^4))] with M hM hbig
  intro a b ha hb hab hbM h
  change _ < B at h
  obtain ⟨hp,hq⟩ := close_are_prime ha hb (hab.le.trans hbM) hbM hab.ne
    (h.trans (by linarith only [hM]))
  obtain ⟨hgap,hsize⟩ := close_bound hp hq hab hbM h
  have hle : b-a ≤ d := by
    have : 3*(b-a) < 3*d+1 := by
      unfold B at hgap
      rw [← Nat.cast_sub hab.le] at hgap
      exact_mod_cast hgap
    omega
  have hna : N ≤ a := by
    by_contra! hlt
    have he : (b:ℝ) ≤ N+(d:ℝ) := by exact_mod_cast (show b ≤ N+d by omega)
    have hx : (M:ℝ) ≤ (M:ℝ)^4 := le_self_pow₀
      (by unfold B at hM; linarith only [hM,Nat.cast_nonneg (α := ℝ) d]) (by decide)
    have hy : B*(b:ℝ)^4 ≤ B*(N+(d:ℝ))^4 := by unfold B; gcongr
    exact hbig.not_ge (hx.trans (hsize.le.trans hy))
  refine ⟨hp,hq,?_⟩
  by_contra hne
  exact hN a hna (b-a) (Finset.mem_range.mpr (by omega))
    ⟨by omega,hp,by rwa [Nat.add_sub_of_le hab.le]⟩

/-- Convergence to the least possible value is stronger than its
occurrence as a subsequential limit. Only smaller gaps are excluded. -/
theorem minimum_tendsto_iff {d : ℕ} (hd : 0 < d) (hmin : ∀ e, RecurringGap e → d ≤ e) :
    Tendsto scaledMinimum atTop (𝓝 (3*(d:ℝ))) ↔ GapNearCutoff d := by
  constructor
  · intro h r hr hr'
    have hc : 3*(d:ℝ) < 3*d/r^4 := by
      apply (lt_div_iff₀ (by positivity)).mpr
      exact mul_lt_of_lt_one_right (by positivity) (pow_lt_one₀ hr.le hr' (by decide))
    let B := min (3*(d:ℝ)+1) (3*d/r^4)
    filter_upwards [h.eventually (gt_mem_nhds (lt_min (lt_add_one _) hc)),exact_gap hmin,
      eventually_ge_atTop 3] with M hM exactM hm
    obtain ⟨p,q,hp,hq,hpq,hqM,hs⟩ := (minimum_lt_iff hm B).mp hM
    obtain ⟨hu,hv,rfl⟩ := exactM p q hp hq hpq hqM (hs.trans_le (min_le_left _ _))
    refine ⟨p,hu,hv,hqM,?_⟩
    have hl := (prime_separation hu hv hpq).trans (le_abs_self _)
    rw [Nat.cast_add,add_sub_cancel_left] at hl
    have hupp := (lt_div_iff₀' (by positivity : 0 < r^4)).mp (hs.trans_le (min_le_right _ _))
    rw [← mul_assoc,← mul_pow] at hupp
    by_contra! hle
    have hu' := (div_le_iff₀' (by positivity)).mp hl
    rw [← Nat.cast_add] at hu'
    exact hupp.not_ge (hu'.trans (mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg _)))
  intro h
  refine tendsto_order.mpr ⟨fun _ hl => (minimum_lower hmin).mono fun _ hx => hl.trans_le hx,?_⟩
  intro B hB
  have hcont : Tendsto (fun r : ℝ => r^4 * B) (𝓝[<] 1) (𝓝 B) := by
    simpa using (((continuous_pow 4).continuousAt (x := (1:ℝ))).tendsto.mul_const B).mono_left
      nhdsWithin_le_nhds
  obtain ⟨r,hr,hr₀,hr₁⟩ := ((hcont.eventually (lt_mem_nhds hB)).and
    (show ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Set.Ioo 0 1 from Ioo_mem_nhdsLT zero_lt_one)).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((scaled_limit d).eventually (gt_mem_nhds hr))
  filter_upwards [h r hr₀ hr₁,eventually_ge_atTop 3,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop ((N+(d:ℝ))/r))] with M hw hM hsize
  obtain ⟨p,hp,hq,hqM,hcut⟩ := hw
  have hn : N ≤ p := by
    have hs := ((div_lt_iff₀' hr₀).mp hsize).trans hcut
    rw [Nat.cast_add] at hs
    exact Nat.cast_le (α := ℝ) |>.mp (by linarith only [hs])
  refine (minimum_lt_iff hM B).mpr
    ⟨p,p+d,prime_shift_power hp,prime_shift_power hq,by omega,hqM,?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ r^4 by positivity)
  rw [← mul_assoc,← mul_pow]
  have hlim := hN p hn
  rw [← prime_scaled hp hq hd] at hlim
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg _)) hlim

theorem minimum_tends_six :
    Tendsto scaledMinimum atTop (𝓝 6) ↔ GapNearCutoff 2 := by
  have hmin (e : ℕ) (h : RecurringGap e) : 2 ≤ e := by
    obtain ⟨p,hp,hu,hv⟩ := frequently_atTop.mp h.2 3
    obtain ⟨x,hx⟩ := hu.odd_of_ne_two (by omega)
    obtain ⟨y,hy⟩ := hv.odd_of_ne_two (by omega)
    have := h.1
    omega
  convert minimum_tendsto_iff (by decide : 0 < 2) hmin using 2
  norm_num

end NumberTheory.Correlations
