module

public import NumberTheory.Correlations.PrimeGaps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact fourth-order limits for prime-power shifts
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations
open Finset Real Filter Topology

/-- Measure each gap in units of the inverse fourth power of the
larger shift, which tends to infinity. -/
def PowerLimit (r : ℝ) : Prop :=
  ∃ a b : ℕ → ℕ, (∀ n, IsPrimePow (a n) ∧ IsPrimePow (b n) ∧ a n < b n) ∧
    Tendsto b atTop atTop ∧
    Tendsto (fun n => (b n:ℝ)^4 * |coefficient (a n) - coefficient (b n)|) atTop (𝓝 r)

variable {r : ℝ} {d : ℕ}

theorem powerLimit_of_gap (hd : 0 < d)
    (h : ∃ᶠ p : ℕ in atTop, p.Prime ∧ (p+d).Prime) : PowerLimit (3*(d:ℝ)) := by
  choose p hp hq using (frequently_atTop.mp h)
  have ht : Tendsto p atTop atTop := tendsto_atTop_mono hp tendsto_id
  refine ⟨p,fun n => p n + d,fun n =>
    ⟨prime_shift_power (hq n).1,prime_shift_power (hq n).2,Nat.lt_add_of_pos_right hd⟩,
    tendsto_atTop_mono (fun n => Nat.le_add_right (p n) d) ht,?_⟩
  exact ((scaled_limit d).comp ht).congr fun n =>
    (prime_scaled (hq n).1 (hq n).2 hd).symm

private theorem bounded_gaps (h : PowerLimit r) :
    ∃ d : ℕ, 0 < d ∧ ∃ p : ℕ → ℕ, Tendsto p atTop atTop ∧
      (∀ n, (p n).Prime ∧ (p n+d).Prime) ∧
      Tendsto (fun n => scaled (p n) d) atTop (𝓝 r) := by
  obtain ⟨a,b,ha,hb,hl⟩ := h
  let B := r+1
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hb
  have hf : ∃ᶠ n in atTop, ∃ d ∈ range ⌈B⌉₊, 0 < d ∧
      (a n).Prime ∧ (a n+d).Prime ∧ b n = a n+d := by
    apply Eventually.frequently
    filter_upwards [hl.eventually (gt_mem_nhds (show r < B by unfold B; linarith)),
      ht.eventually (eventually_gt_atTop (8*B))] with n hn hm
    change 8*B < (b n:ℝ) at hm
    obtain ⟨hp,hq,hpq⟩ := ha n
    obtain ⟨hp,hq⟩ := close_are_prime hp hq hpq.le le_rfl hpq.ne
      (hn.trans (by linarith))
    have h₁ := (close_bound hp hq hpq le_rfl hn).1
    refine ⟨b n - a n,mem_range.mpr (Nat.lt_ceil.mpr ?_),by omega,hp,
      by rwa [Nat.add_sub_of_le hpq.le],(Nat.add_sub_of_le hpq.le).symm⟩
    rw [Nat.cast_sub hpq.le]
    linarith [show (a n:ℝ) < b n by exact_mod_cast hpq]
  obtain ⟨d,_,hd⟩ := (frequently_exists_finset _).mp hf
  choose φ hφ hd' using (frequently_atTop.mp hd)
  have htφ : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hp (n) := (hd' n).2.1
  have hq (n) := (hd' n).2.2.1
  have he (n) := (hd' n).2.2.2
  refine ⟨d,(hd' 0).1,a ∘ φ,?_,fun n => ⟨hp n,hq n⟩,?_⟩
  · apply tendsto_atTop.2
    intro m
    filter_upwards [(hb.comp htφ).eventually (eventually_ge_atTop (m+d))] with n hn
    simp only [Function.comp_apply,he] at hn ⊢
    omega
  exact (hl.comp htφ).congr fun n => by
    simp only [Function.comp_apply,he]
    exact prime_scaled (hp n) (hq n) (hd' n).1

/-- No accumulation value between these discrete levels is possible.
Each level records recurrence of the corresponding prime difference. -/
theorem power_limit_iff : PowerLimit r ↔
    ∃ d : ℕ, 0 < d ∧ r = 3*(d:ℝ) ∧ ∃ᶠ p : ℕ in atTop, p.Prime ∧ (p+d).Prime := by
  refine ⟨fun h => ?_, fun ⟨_,hd,he,hf⟩ => he.symm ▸ powerLimit_of_gap hd hf⟩
  obtain ⟨d,hd,p,hp,hq,hl⟩ := bounded_gaps h
  refine ⟨d,hd,tendsto_nhds_unique hl ((scaled_limit d).comp hp),frequently_atTop.mpr ?_⟩
  intro N
  obtain ⟨n,hn⟩ := (hp.eventually (eventually_ge_atTop N)).exists
  exact ⟨p n,hn,hq n⟩

theorem power_limit_six : PowerLimit 6 ↔
    ∃ᶠ p : ℕ in atTop, p.Prime ∧ (p+2).Prime := by
  rw [power_limit_iff]
  refine ⟨fun ⟨d,_,he,h⟩ => ?_,fun h => ⟨2,by decide,by norm_num,h⟩⟩
  have hd : (d:ℝ) = 2 := by linarith
  rwa [show d = 2 by exact_mod_cast hd] at h

end NumberTheory.Correlations
