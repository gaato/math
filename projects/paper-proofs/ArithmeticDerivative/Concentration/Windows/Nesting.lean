module

public import ArithmeticDerivative.Concentration.Windows.PatternBounds
public import ArithmeticDerivative.Concentration.Windows.Populations
public import NumberTheory.Distribution.DyadicGaps.Scores
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing adjacent intervals on a common periodic mesh
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows
open Real Filter Topology Finset Phase NumberTheory.Distribution
open NumberTheory.Distribution.DyadicGaps
open scoped Classical


variable {m K k j R n i : ℕ} {a r s t ε : ℝ}

/-- Successful indices in a slice of the size scale, open at the left. -/
def slice (m K : ℕ) (a : ℝ) (k : ℕ) (s t : ℝ) :=
  (Ioc (limitX m a k s) (limitX m a k t)).filter (success m K a)

theorem mem_slice (hs : 0 ≤ s) (ht : 0 ≤ t) :
    n ∈ slice m K a k s t ↔
      (s * size m a k < n ∧ (n:ℝ) ≤ t * size m a k) ∧ success m K a n := by
  rw [slice,mem_filter,mem_Ioc,limitX,limitX,Nat.floor_lt (mul_nonneg hs (size_pos ..).le),
    Nat.le_floor_iff (mul_nonneg ht (size_pos ..).le)]

theorem mem_slice_mesh (hj : j ≤ k) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    2^(k-j)*i ∈ slice m K a k s t ↔
      (s * meshScale m a j k < i ∧ (i:ℝ) ≤ t * meshScale m a j k) ∧
        success m K a (2^(k-j)*i) := by
  have h : size m a k = meshScale m a j k * (2:ℝ)^(k-j) := by
    rw [mul_comm,meshScale,← mul_assoc,← pow_add,Nat.sub_add_cancel hj,size]
  rw [mem_slice hs ht,h,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_comm ((2:ℝ)^(k-j)),← mul_assoc,← mul_assoc,mul_lt_mul_iff_left₀ (by positivity),
    mul_le_mul_iff_left₀ (by positivity)]

private theorem slide (hr : 0 < r) (hrs : r < s) (he : s-r = t-s)
    (hj : j ≤ k) {d : ℕ} (hd : (d:ℝ) ≤ (s-r)*meshScale m a j k)
    (hm : meshPeriod R j ∣ d)
    (hi : 2^(k-j)*i ∈ slice m K a k s t) (hu : i ≤ ⌊s*meshScale m a j k⌋₊+d)
    (h₁ : i ∉ errors m K a s R j k) (h₂ : i-d ∉ errors m K a s R j k) :
    2^(k-j)*(i-d) ∈ slice m K a k r s ∧ d ≤ i := by
  have hs := hr.trans hrs
  have ht : s < t := by linarith
  let L := meshScale m a j k
  have hl : 0 < L := meshScale_pos ..
  obtain ⟨⟨h₃,h₄⟩,h₅⟩ := (mem_slice_mesh hj hs.le (hs.trans ht).le).mp hi
  have hr' := mul_pos hr hl
  have hd' : (d:ℝ) < i := by dsimp [L] at *; linarith
  have hd'' := (Nat.cast_lt.mp hd').le
  have hlo : r * L < ((i-d:ℕ):ℝ) := by
    rw [Nat.cast_sub hd'']
    dsimp [L] at *
    linarith
  have hhi : ((i-d:ℕ):ℝ) ≤ s*L :=
    (Nat.le_floor_iff (mul_pos hs hl).le).mp (Nat.sub_le_iff_le_add.mpr hu)
  have hw := (no_error h₁ ((mul_pos hs hl).trans h₃)
    (h₄.trans (mul_le_mul_of_nonneg_right (by linarith) hl.le))).mp h₅
  have hmod : i ≡ i-d [MOD meshPeriod R j] := by
    have H := (Nat.modEq_zero_iff_dvd.mpr hm).add_left (i-d)
    rwa [Nat.sub_add_cancel hd'',add_zero] at H
  rw [weight_mod a (2^k) _ _ hmod] at hw
  refine ⟨(mem_slice_mesh hj hr.le hs.le).mpr ⟨⟨hlo,hhi⟩,?_⟩,hd''⟩
  apply (no_error h₂ (hr'.trans hlo)
    (hhi.trans (mul_le_mul_of_nonneg_right (by linarith) hl.le))).mpr
  exact (Nat.cast_le.mpr (Nat.sub_le i d)).trans hw

private theorem mesh_shift (m K : ℕ) (a : ℝ) (hr : 0 < r) (hrs : r < s)
    (he : s-r = t-s) (hj : j ≤ k) (R : ℕ) :
    ∃ v : ℕ, (slice m K a k s t \ (slice m K a k r s).image (· + v)).card ≤
      (offGrid (slice m K a k s t) (2^(k-j))).card +
      2 * (errors m K a s R j k).card + (meshPeriod R j+1) := by
  let L := meshScale m a j k
  let M := meshPeriod R j
  let q := 2^(k-j)
  let d := ⌊(s-r)*L⌋₊ / M * M
  let E := errors m K a s R j k
  let V := Ioc (⌊s*L⌋₊+d) ⌊t*L⌋₊
  let A := slice m K a k r s
  let B := slice m K a k s t
  have hs := hr.trans hrs
  have ht : s < t := by linarith
  have hl : 0 < L := meshScale_pos ..
  have hm : 0 < M := meshPeriod_pos ..
  have hd : (d:ℝ) ≤ (s-r)*L := (Nat.le_floor_iff
    (mul_pos (sub_pos.mpr hrs) hl).le).mp (Nat.div_mul_le_self ..)
  have hl' : (s-r)*L < d + (M:ℝ) := by
    have hd' : ⌊(s-r)*L⌋₊ < d+M := Nat.lt_div_mul_add hm
    exact (Nat.floor_lt (mul_pos (sub_pos.mpr hrs) hl).le).mp hd' |>.trans_eq
      (Nat.cast_add ..)
  have hv : V.card ≤ M+1 := by
    have h₁ := Nat.lt_floor_add_one (s*L)
    have h₂ := Nat.floor_le (mul_pos (hs.trans ht) hl).le
    have h₃ : ⌊t*L⌋₊ ≤ ⌊s*L⌋₊ + d + (M+1) := by
      have hh := congrArg (· * L) he
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      linarith
    unfold V
    rw [Nat.card_Ioc]
    omega
  have hsub : B \ A.image (· + q*d) ⊆
      offGrid B q ∪ E.image (q * ·) ∪ E.image (fun i => q*(i+d)) ∪ V.image (q * ·) := by
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_sdiff.mp hn
    simp only [mem_union]
    by_cases hq : q ∣ n
    · obtain ⟨i,rfl⟩ := hq
      by_cases hv : ⌊s*L⌋₊ + d < i
      · have h₁ := ((mem_slice_mesh hj hs.le (hs.trans ht).le).mp hn).1.2
        exact Or.inr (mem_image.mpr ⟨i,mem_Ioc.mpr ⟨hv,Nat.le_floor h₁⟩,rfl⟩)
      have hi : d ≤ i := by
        have h₁ := ((mem_slice_mesh hj hs.le (hs.trans ht).le).mp hn).1.1
        apply (Nat.cast_le (α := ℝ)).mp
        change s*L < i at h₁
        linarith [mul_pos hr hl]
      by_cases h₁ : i ∈ E
      · exact Or.inl (Or.inl (Or.inr (mem_image.mpr ⟨i,h₁,rfl⟩)))
      by_cases h₂ : i-d ∈ E
      · exact Or.inl (Or.inr (mem_image.mpr ⟨i-d,h₂,by rw [Nat.sub_add_cancel hi]⟩))
      have h := slide hr hrs he hj hd (dvd_mul_left ..) hn (le_of_not_gt hv) h₁ h₂
      exact (hn' (mem_image.mpr ⟨q*(i-d),h.1,by
        rw [← mul_add,Nat.sub_add_cancel hi]⟩)).elim
    exact Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨hn,hq⟩)))
  refine ⟨q*d,(card_le_card hsub).trans ?_⟩
  have h₁ := (card_union_le (offGrid B q) (E.image (q * ·))).trans
    (Nat.add_le_add_left card_image_le _)
  have h₂ := (card_union_le (offGrid B q ∪ E.image (q * ·)) (E.image (fun i => q*(i+d)))).trans
    (Nat.add_le_add h₁ card_image_le)
  have h₃ := (card_union_le (offGrid B q ∪ E.image (q * ·) ∪ E.image (fun i => q*(i+d)))
    (V.image (q * ·))).trans (Nat.add_le_add h₂ (card_image_le.trans hv))
  exact h₃.trans (by simp only [two_mul,add_assoc]; exact le_rfl)


/-- After translating by a whole number of mesh periods, all but a
negligible fraction of the successes in the second interval are also
present in the first. The translation can depend on the tolerance. -/
theorem nesting (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (hr : 0 < r) (hrs : r < s) (he : s-r = t-s) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ v : ℕ,
      ((slice m K a k s t \ (slice m K a k r s).image (· + v)).card:ℝ) ≤
        ε * scale m a k := by
  have hs := hr.trans hrs
  have ht : 0 < t := by linarith
  have hw := window_phase m ha hs
  obtain ⟨j,hj⟩ := (scaled_low m K ha (by positivity : 0 < s/2) (2*s)
    (by positivity : 0 < ε/4)).exists
  obtain ⟨R,hR⟩ := (mesh_agreement hm K ha (k := id) (u := fun k => 2^k)
    tendsto_id (fun _ => .of_forall fun _ => Nat.ModEq.refl _)
    (by positivity : 0 < 2*s) (by positivity : 0 < ε/4/(2:ℝ)^j) j).exists
  filter_upwards [eventually_ge_atTop j,hR,hw.eventually (le_mem_nhds (by linarith : s/2 < s)),
    hw.eventually (ge_mem_nhds (by linarith : s < 2*s)),
    hw.eventually (le_mem_nhds (by linarith : t/2 < s)),
    ((scale_top m ha).const_mul_atTop (by positivity : 0 < ε/4)).eventually
      (eventually_ge_atTop ((meshPeriod R j:ℝ)+1))] with k hk hk' hl hu hh hM
  have hsub : offGrid (slice m K a k s t) (2^(k-j)) ⊆
      offGrid (block m K a (window m a s k)) (2^(k-j)) := by
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨mem_block.mpr ⟨⟨(mem_Ioc.mp (mem_filter.mp hn).1).1,?_⟩,
      (mem_filter.mp hn).2⟩,hn'⟩
    have h := (le_div_iff₀ (size_pos ..)).mp hh
    have ht' := ((mem_slice hs.le ht.le).mp hn).1.2
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    linarith
  have h₁ := (Nat.cast_le.mpr (card_le_card hsub)).trans (hj k hk _ hl hu)
  have h₂ := (errors_le m K a s R j k).trans hk'
  simp only [id_eq,meshScale,
    ← mul_assoc,div_mul_cancel₀ _ (show (2:ℝ)^j ≠ 0 by positivity)] at h₂
  obtain ⟨v,hv⟩ := mesh_shift m K a hr hrs he hk R
  refine ⟨v,(Nat.cast_le.mpr hv).trans ?_⟩
  push_cast
  change (meshPeriod R j:ℝ)+1 ≤ ε/4 * scale m a k at hM
  linarith only [h₁,h₂,hM]

end ArithmeticDerivative.Collision.Ordinary.Windows
