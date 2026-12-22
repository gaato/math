module

public import ArithmeticDerivative.Concentration.Windows.GapLaws
public import ArithmeticDerivative.Concentration.Windows.Matching
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized consecutive-pair counts at a fixed dyadic depth

Compare the actual sample on the grid of mesh 2^(k-j) to its periodic
population. Both counts use the same window boundaries up to rounding.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows

open Finset Real Filter Topology NumberTheory.Distribution
open NumberTheory.Distribution.Moving NumberTheory.Distribution.DyadicGaps
open NumberTheory.Distribution.PrimeArcs.Pair (factor)
open Phase

variable {a t ε : ℝ} {m : ℕ} {k : ℕ → ℕ} {u : Bool}

abbrev window (m : ℕ) (a t : ℝ) (k : ℕ) := limitX m a k t

theorem window_phase (m : ℕ) (ha : topRate < a) (ht : 0 < t) :
    Tendsto (fun k => (window m a t k:ℝ)/size m a k) atTop (𝓝 t) :=
  (tendsto_nat_floor_mul_div_atTop ht.le).comp (size_top m ha)

private theorem round_grid {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : 0 < x) :
    2*⌊x*q⌋₊/q ≤ ⌊2*x⌋₊ ∧ ⌊2*x⌋₊ ≤ 2*⌊x*q⌋₊/q+2 := by
  constructor
  · apply Nat.le_floor
    have h := Nat.div_mul_le_self (2*⌊x*q⌋₊) q
    have hr : (↑(2*⌊x*q⌋₊/q):ℝ)*q ≤ 2*⌊x*q⌋₊ := by exact_mod_cast h
    apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < q)).mp
    linarith [Nat.floor_le (show 0 ≤ x*q by positivity)]
  let b := 2*⌊x*q⌋₊/q
  have hu : 2*⌊x*q⌋₊ < (b+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self b)
  have hr : 2*(⌊x*q⌋₊:ℝ) < (b+1:ℝ)*q := by exact_mod_cast hu
  suffices ⌊2*x⌋₊ < b+3 by change _ ≤ b+2; omega
  apply (Nat.floor_lt (by positivity)).mpr
  push_cast
  apply (mul_lt_mul_iff_left₀ (by positivity : (0:ℝ) < q)).mp
  linarith [Nat.lt_floor_add_one (x*q),show (1:ℝ) ≤ q by exact_mod_cast hq]

private theorem window_grid (m : ℕ) (a t : ℝ) {j v : ℕ} (hj : j ≤ v) :
    window m a t v = ⌊t*meshScale m a j v*(↑(2^(v-j):ℕ):ℝ)⌋₊ := by
  rw [window,limitX,size,meshScale,Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  rw [show t*(2^j*scale m a v)*2^(v-j) = t*(2^j*2^(v-j)*scale m a v) by ring,
    ← pow_add,Nat.add_sub_of_le hj]

private theorem window_member (m K : ℕ) (a : ℝ) (ht : 0 < t) {j v : ℕ} (hj : j ≤ v)
    (i : ℕ) :
    2^(v-j)*i ∈ block m K a (window m a t v) ↔
      t < (i:ℝ)/meshScale m a j v ∧ i ≤ 2*window m a t v/2^(v-j) ∧
      success m K a (2^(v-j)*i) := by
  have hs := meshScale_pos m a j v
  have he : window m a t v < 2^(v-j)*i ↔ t < (i:ℝ)/meshScale m a j v := by
    rw [window_grid m a t hj,Nat.floor_lt (by positivity),Nat.cast_mul,
      lt_div_iff₀ hs,mul_comm (↑(2^(v-j):ℕ):ℝ)]
    exact mul_lt_mul_iff_left₀ (by positivity)
  rw [mem_block,he,Nat.le_div_iff_mul_le (by positivity),mul_comm i,and_assoc,success]


/-- Consecutive pairs one coarse unit apart on the refined grid. -/
def meshCount (m K : ℕ) (a t : ℝ) (j v : ℕ) :=
  (links (block m K a (window m a t v)) (2^(v-j)) (2^j)).card

def meshPopulation (a t : ℝ) (R j : ℕ) (u : Bool) :=
  (2:ℝ)^j * population t (weight a R j (factor u)) (2^j) (meshPeriod R j)

theorem population_estimate (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (hk : Tendsto k atTop atTop) (hmod : ∀ R, ∀ᶠ n in atTop,
      2^k n ≡ factor u [MOD period R]) (ht : 0 < t) (he : 0 < ε) (j : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∀ᶠ n in atTop,
      |(meshCount m K a t j (k n):ℝ)/scale m a (k n) - meshPopulation a t R j u| ≤ ε := by
  let B v := 2*window m a t v/2^(v-j)
  have hB : ∀ᶠ n in atTop, B (k n) ≤ ⌊2*t*meshScale m a j (k n)⌋₊ ∧
      ⌊2*t*meshScale m a j (k n)⌋₊ ≤ B (k n)+2 := by
    filter_upwards [hk.eventually (eventually_ge_atTop j)] with n hn
    unfold B
    rw [window_grid m a t hn,mul_assoc (2:ℝ) t]
    exact round_grid (q := 2^(k n-j)) (by positivity) (mul_pos ht (meshScale_pos m a j (k n)))
  let η := ε/(2:ℝ)^j
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [mesh_agreement (u := fun _ => factor u) hm K ha hk hmod (show 0 < 3*t by positivity)
      (show 0 < η/(2*((↑(2^j:ℕ):ℝ)+1)) by positivity) j] with R hR
  have h := population_approx (a := fun n => meshScale m a j (k n))
    ((meshScale_top m ha j).comp hk) (fun _ => meshScale_pos ..) ht
    (fun i => (weight_pos a R j (factor u) i).le) (meshPeriod_pos R j) (weight_mod a (factor u)) (2^j) hη
    ((hk.eventually (eventually_ge_atTop j)).mono (fun _ hn => window_member m K a ht hn)) hB hR
  filter_upwards [h] with n hn
  have hs : block m K a (window m a t (k n)) ⊆ Ioc 0 (2*window m a t (k n)) := fun i hi =>
    mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_block.mp hi).1.1,(mem_block.mp hi).1.2⟩
  have heq : (meshCount m K a t j (k n):ℝ)/scale m a (k n) =
      2^j * ((meshCount m K a t j (k n):ℝ)/meshScale m a j (k n)) := by
    unfold meshScale
    field_simp
  rw [heq,meshPopulation,← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^j),
    meshCount,link_count hs (by positivity) (by positivity)]
  exact (le_div_iff₀' (by positivity : (0:ℝ) < 2^j)).mp hn


/-- The separation survives integration over the whole window and is
uniform in the depth j of the dyadic grid. -/
theorem population_separation (ha : topRate < a) :
    ∀ᶠ t : ℝ in atTop, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ R : ℕ in atTop, ∀ j : ℕ,
      δ ≤ meshPopulation a t R j true - meshPopulation a t R j false := by
  let c := log 4 * gamma a
  have hc : 0 < c := mul_pos log_four_pos (zero_lt_one.trans (gamma_gt ha))
  have hm : log 2 ≤ c :=
    (log_le_log (by norm_num) (by norm_num : (2:ℝ) ≤ 4)).trans
      (le_mul_of_one_le_right log_four_pos.le (gamma_gt ha).le)
  have hx : Tendsto (fun t : ℝ => ⌊log t / c⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_log_atTop.atTop_div_const hc)
  filter_upwards [eventually_ge_atTop (1:ℝ),hx.eventually
    (PrimeArcs.Pair.gap_comparison (beta_pos ha) (beta_lt ha).le)] with t ht h
  obtain ⟨δ,hδ,J,hJ⟩ := h
  have ht' := zero_lt_one.trans_le ht
  refine ⟨t*δ,mul_pos ht' hδ,?_⟩
  filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop (3^J)] with R hR hr j
  refine population_compare ht' (fun i => (weight_pos a R j (factor true) i).le)
    (fun i => (weight_pos a R j (factor false) i).le) _ _ ?_
  intro z hz
  have hp := ht'.trans hz.1
  have hlow : (⌊log t / c⌋₊:ℝ) ≤ log z / c :=
    (Nat.floor_le (div_nonneg (log_nonneg ht) hc.le)).trans
      (div_le_div_of_nonneg_right (log_le_log ht' hz.1.le) hc.le)
  have hu : log z / c ≤ (⌊log t / c⌋₊:ℝ) + 2 := by
    have hh := log_le_log hp hz.2
    rw [log_mul (by norm_num) ht'.ne'] at hh
    have hl := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (log t / c))
    rw [div_le_iff₀ hc]
    linarith
  have hg := hJ (E := fun p => Nat.log p R) (N := R) (s := PrimeArcs.odds (R+1))
    (PrimeArcs.odds_iff.mpr ⟨by decide,le_rfl,by omega⟩) (fun p h =>
      ⟨(PrimeArcs.odds_iff.mp h).1,(PrimeArcs.odds_iff.mp h).2.1⟩)
    (fun p _ => Nat.log_le_self p R) (Nat.le_log_of_pow_le (by decide) hr) hlow hu j
  have hw (u : Bool) (i : ℕ) : z ≤ weight a R j (factor u) i ↔ log z / c ≤
      PrimeArcs.Pair.value (beta a) (PrimeArcs.odds (R+1)) (fun p => Nat.log p R) R j u i := by
    rw [weight,← log_le_iff_le_exp hp,div_le_iff₀' hc]
    rfl
  simp only [hw]
  exact hg

end ArithmeticDerivative.Collision.Ordinary.Windows
