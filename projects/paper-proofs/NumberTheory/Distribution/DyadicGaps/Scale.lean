module

public import NumberTheory.Distribution.DyadicGaps.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Samples concentrated on dyadic grids

The exponent θ normalizes gaps by X^θ in a block of size X.
A lower bound on sample size and an upper bound on the number
of points outside a dyadic progression suffice.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps

open Finset Real Filter Topology

/-- Up to a constant, the sample contains at least X/X^θ points.
The fraction of points missing a grid of step q = 2^k is at most
a constant times q/X^θ. -/
def Concentrated (s : ℕ → Finset ℕ) (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    (∀ i ∈ s X, i ≤ 2*X) ∧
    (X:ℝ) ≤ C*(s X).card*(X:ℝ)^θ ∧
    ∀ k : ℕ, ((offGrid (s X) (2^k)).card:ℝ)*(X:ℝ)^θ ≤ C*2^k*(s X).card

variable {s : ℕ → Finset ℕ} {θ u : ℝ}

private theorem grid_size {s : Finset ℕ} {C v : ℝ} {q X M : ℕ}
    (hx : 0 < X) (hq : 0 < q) (hc : 0 < C) (hv : 0 < v)
    (hs : ∀ i ∈ s, i ≤ 2*X) (hl : (X:ℝ) ≤ C*s.card*v)
    (hb : ((offGrid s q).card:ℝ)*v ≤ C*q*s.card)
    (hi : 24*C < (q:ℝ)/v*M) (hj : (q:ℝ)/v ≤ 1/(16*C)) (hu : q*M ≤ X) :
    0 < s.card ∧ 3*s.card ≤ 4*(regular s q M).card := by
  have h₀ : 0 < s.card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,mul_zero,zero_mul] at hl
    exact hl.not_gt (Nat.cast_pos.mpr hx)
  have hm : 0 < M := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,mul_zero] at hi
    exact hi.not_ge (by positivity)
  have h₁ : 16*((offGrid s q).card:ℝ) ≤ s.card := by
    rw [div_le_div_iff₀ hv (by positivity)] at hj
    apply (mul_le_mul_iff_left₀ hv).mp
    linarith only [hb,mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℝ) s.card)]
  have h₂ : 8*(2*X/(q*M)+1) ≤ s.card := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ hv] at hi
    have he : (24:ℝ)*X ≤ s.card*(q:ℝ)*M := by
      linarith only [hl,mul_le_mul_of_nonneg_right hi.le (Nat.cast_nonneg (α := ℝ) s.card)]
    have h₃ : 24*X ≤ s.card*(q*M) := by rw [← mul_assoc]; exact_mod_cast he
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hq hm)
    rw [mul_assoc,add_mul,one_mul]
    have := Nat.div_mul_le_self (2*X) (q*M)
    omega
  have ht : 16*(offGrid s q).card ≤ s.card := by exact_mod_cast h₁
  have := exceptional hs hq hm
  exact ⟨h₀,by omega⟩

/-- The scale may vary arbitrarily within constant positive factors of X^θ. -/
def ComparableScale (w : ℕ → ℝ) (θ : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ X : ℕ in atTop,
    a*(X:ℝ)^θ ≤ w X ∧ w X ≤ b*(X:ℝ)^θ

variable {w : ℕ → ℝ}

theorem power_scale (θ : ℝ) : ComparableScale (fun X : ℕ => (X:ℝ)^θ) θ :=
  ⟨1,1,one_pos,one_pos,.of_forall fun _ => by simp⟩

theorem ComparableScale.tendsto (hw : ComparableScale w θ) (ht : 0 < θ) :
    Tendsto w atTop atTop := by
  obtain ⟨a,_,ha,_,hs⟩ := hw
  exact tendsto_atTop_mono' _ (hs.mono fun _ h => h.1)
    (((tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop ha)

/-- A whole interval of ratios q/w(X) gives a fixed finite grid that
captures at least three quarters of all points as starts of gaps. -/
theorem Concentrated.grids (h : Concentrated s θ) (ht : θ < 1) (hw : ComparableScale w θ) :
    ∃ u : ℝ, 0 < u ∧ ∃ M : ℕ, 0 < M ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℕ,
      (2:ℝ)^k / w X ∈ Set.Ioo u (4*u) →
      0 < (s X).card ∧ 3*(s X).card ≤ 4*(regular (s X) (2^k) M).card := by
  obtain ⟨C,hc,hs⟩ := h
  obtain ⟨a,b,ha,hb,hw⟩ := hw
  let u := 1/(64*C*b)
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (24*C/(u*a))
  rw [div_lt_iff₀ (mul_pos hu ha)] at hM
  have hm : 0 < M := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,zero_mul] at hM
    exact hM.not_ge (by positivity)
  have hX := (tendsto_rpow_atTop (sub_pos.mpr ht)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨u,hu,M,hm,?_⟩
  filter_upwards [hs,hX.eventually (eventually_ge_atTop (4*u*b*M)),hw,eventually_gt_atTop 0]
    with X hx hX hw hx' k hk
  obtain ⟨hb,hl,hb'⟩ := hx
  have hp := rpow_pos_of_pos (show (0:ℝ)<X by positivity) θ
  have hwp := (mul_pos ha hp).trans_le hw.1
  have hlow : u*a ≤ (2:ℝ)^k/(X:ℝ)^θ := by
    rw [le_div_iff₀ hp,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hw.1 hu.le).trans ((lt_div_iff₀ hwp).mp hk.1).le
  have hhigh : (2:ℝ)^k ≤ 4*u*b*(X:ℝ)^θ := by
    rw [mul_assoc]
    exact ((div_lt_iff₀ hwp).mp hk.2).le.trans (mul_le_mul_of_nonneg_left hw.2 (by positivity))
  apply grid_size hx' (q := 2^k) (by positivity) hc hp hb hl
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hb' k
  · rw [Nat.cast_pow,Nat.cast_ofNat]
    linarith only [hM,mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg (α := ℝ) M)]
  · rw [Nat.cast_pow,Nat.cast_ofNat]
    apply ((div_le_iff₀ hp).mpr hhigh).trans_eq
    unfold u
    field_simp
    ring
  change 4*u*b*M ≤ (X:ℝ)^(1-θ) at hX
  have ht' : (X:ℝ)^(1-θ) * (X:ℝ)^θ = X := by
    rw [← rpow_add (by positivity),sub_add_cancel,rpow_one]
  have h₃ : (2:ℝ)^k*M ≤ X := by
    linarith only [mul_le_mul_of_nonneg_right hhigh (Nat.cast_nonneg (α := ℝ) M),
      mul_le_mul_of_nonneg_right hX hp.le,ht']
  exact_mod_cast h₃

/-- Every prescribed positive phase occurs asymptotically. -/
theorem phase (ht : 0 < θ) (hu : 0 < u) :
    ∃ X : ℕ → ℕ, Tendsto X atTop atTop ∧
      Tendsto (fun k => (2:ℝ)^k/(X k:ℝ)^θ) atTop (𝓝 u) := by
  let y := fun k : ℕ => ((2:ℝ)^k/u)^θ⁻¹
  have hy : Tendsto y atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr ht)).comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_div_const hu)
  refine ⟨fun k => ⌊y k⌋₊,tendsto_nat_floor_atTop.comp hy,?_⟩
  have h := ((tendsto_nat_floor_div_atTop.comp hy).rpow_const (p := θ) (Or.inr ht.le))
  rw [one_rpow] at h
  have h' := (tendsto_const_nhds (x := u)).div h one_ne_zero
  rw [div_one] at h'
  apply h'.congr
  intro k
  change u / ((⌊y k⌋₊:ℝ) / y k)^θ = _
  have hp : 0 < y k := by unfold y; positivity
  rw [div_rpow (by positivity) hp.le,div_div_eq_mul_div]
  have he : y k^θ = 2^k/u := rpow_inv_rpow (by positivity) ht.ne'
  rw [he,mul_div_cancel₀ _ hu.ne']

/-- Every open neighborhood of a positive ratio is visited at arbitrarily
large cutoffs, allowing the dyadic grid to depend on the cutoff. -/
def Crosses (w : ℕ → ℝ) : Prop :=
  ∀ v : ℝ, 0 < v → ∀ U ∈ 𝓝 v, ∃ᶠ X : ℕ in atTop, ∃ k : ℕ, (2:ℝ)^k / w X ∈ U

theorem power_crosses (ht : 0 < θ) : Crosses (fun X : ℕ => (X:ℝ)^θ) := by
  intro v hv U hU
  obtain ⟨X,hX,hl⟩ := phase ht hv
  intro hh
  obtain ⟨k,h₁,h₂⟩ := ((hX.eventually hh).and (hl.eventually hU)).exists
  exact h₁ ⟨k,h₂⟩

/-- The first upcrossing of a large level has arbitrarily small
relative overshoot. No monotonicity or lower step bound is needed. -/
theorem crosses_of_steps (ht : Tendsto w atTop atTop)
    (hs : ∀ d : ℝ, 1 < d → ∀ᶠ X : ℕ in atTop, w (X+1) ≤ d * w X) : Crosses w := by
  intro v hv U hU
  obtain ⟨l,r,⟨hl,hr⟩,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  let a := (max l 0 + v)/2
  have ha : 0 < a := by unfold a; linarith [le_max_right l (0:ℝ)]
  have h₁ : l < a := by unfold a; linarith [le_max_left l (0:ℝ)]
  have h₂ : a < v := by unfold a; linarith [max_lt hl hv]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs (v/a) ((one_lt_div ha).mpr h₂))
  apply frequently_atTop.mpr
  intro X
  let L := max N X
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (v*w L) (by norm_num : (1:ℝ)<2)
  have hh : ∃ i, L ≤ i ∧ (2:ℝ)^k ≤ v*w i := by
    obtain ⟨i,hi,hh⟩ := ((eventually_ge_atTop L).and
      (ht.eventually (eventually_ge_atTop ((2:ℝ)^k/v)))).exists
    exact ⟨i,hi,(div_le_iff₀' hv).mp hh⟩
  obtain ⟨hi,hi'⟩ := Nat.find_spec hh
  have hi₁ : L < Nat.find hh := hi.lt_of_ne (fun he => hk.not_ge (he ▸ hi' : (2:ℝ)^k ≤ v*w L))
  let i := Nat.find hh - 1
  have hi₂ : i+1 = Nat.find hh := by unfold i; omega
  have hi₃ : L ≤ i := by omega
  have h₃ : v*w i < (2:ℝ)^k :=
    lt_of_not_ge fun h => Nat.find_min hh (show i < Nat.find hh by omega) ⟨hi₃,h⟩
  have hw := hN i ((le_max_left _ _).trans hi₃)
  rw [hi₂] at hw
  have hp := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity : (0:ℝ)<2^k) hi') hv.le
  refine ⟨_,(le_max_right _ _).trans hi,k,hu ⟨h₁.trans ((lt_div_iff₀' hp).mpr ?_),
    ((div_le_iff₀ hp).mpr hi').trans_lt hr⟩⟩
  apply lt_of_le_of_lt _ h₃
  apply (mul_le_mul_of_nonneg_right hw ha.le).trans_eq
  field_simp

end NumberTheory.Distribution.DyadicGaps
