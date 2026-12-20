module

public import NumberTheory.Correlations.CompositePowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime gaps from fourth-power precision
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations
open Finset Real Filter Topology

variable {p q d : ℕ} {B : ℝ}

def scaled (p d : ℕ) : ℝ :=
  ((p:ℝ)+d)^4 * (gain p 1 - gain (p+d) 1)

private theorem scaled_eq {p : ℕ} (hp : 1 < (p:ℝ)) (d : ℕ) :
    scaled p d =
      (1+2/((p:ℝ)-1))*d*((1+(d:ℝ)/p)^3+(1+(d:ℝ)/p)^2+(1+(d:ℝ)/p)) +
      2*d*(1+1/((p:ℝ)+d-1))*(1/((p:ℝ)-1)) := by
  have hp' := sub_pos.mpr hp
  have hp₀ := zero_lt_one.trans hp
  have hq : 0 < (p:ℝ)+d-1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  unfold scaled gain
  rw [Nat.cast_add]
  norm_num
  field_simp
  ring

/-- The constant in the small spacing from a fixed prime gap d is 3d. -/
theorem scaled_limit (d : ℕ) : Tendsto (fun p => scaled p d) atTop (𝓝 (3*(d:ℝ))) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hm (u : ℝ) : Tendsto (fun n : ℕ => (n:ℝ)+u-1) atTop atTop := by
    apply tendsto_atTop.2
    intro z
    filter_upwards [ht.eventually (eventually_ge_atTop (z-u+1))] with m hm
    linarith
  have hm' : Tendsto (fun n : ℕ => (n:ℝ)-1) atTop atTop := by simpa using hm 0
  have hx := (tendsto_const_nhds (x := (d:ℝ))).div_atTop ht |>.const_add 1
  have hu := (tendsto_const_nhds (x := (2:ℝ))).div_atTop
    hm' |>.const_add 1
  have hv := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (hm d) |>.const_add 1
  have hw := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hm'
  have h := ((hu.mul_const (d:ℝ)).mul (((hx.pow 3).add (hx.pow 2)).add hx)).add
    ((hv.const_mul (2*(d:ℝ))).mul hw)
  rw [show (1+0:ℝ)*d*((1+0:ℝ)^3+(1+0:ℝ)^2+(1+0:ℝ)) + 2*d*(1+0:ℝ)*0 = 3*d by ring] at h
  apply h.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 1)] with p hp
  exact (scaled_eq hp d).symm

theorem prime_scaled (hp : p.Prime) (hq : (p+d).Prime) (hd : 0 < d) :
    ((↑(p+d : ℕ):ℝ)^4 * |coefficient p - coefficient (p+d)|) = scaled p d := by
  have hf := prime_separation hp hq (show p < p+d by omega)
  have h₁ : 0 < ((↑(p+d : ℕ):ℝ)-p) := by rw [Nat.cast_add]; linarith [Nat.cast_pos (α := ℝ) |>.mpr hd]
  rw [abs_of_nonneg (le_trans (by positivity) hf),
    ← sub_sub_sub_cancel_right (coefficient p) (coefficient (p+d)) (coefficient 1),
    prime_shift hp,prime_shift hq,scaled,gain,gain,Nat.cast_add]
/-- Arbitrarily large ranges with a pair of prime powers that cannot
be distinguished at fourth-power precision B. -/
def ClosePowers (B : ℝ) : Prop :=
  ∃ᶠ M : ℕ in atTop, ∃ a b : ℕ, IsPrimePow a ∧ IsPrimePow b ∧
    a < b ∧ b ≤ M ∧ (M:ℝ)^4 * |coefficient a - coefficient b| < B

theorem close_bound (hp : p.Prime) (hq : q.Prime)
    {M : ℕ} (hpq : p < q) (hqM : q ≤ M)
    (h : (M:ℝ)^4 * |coefficient p - coefficient q| < B) :
    3*((q:ℝ)-p) < B ∧ (M:ℝ)^4 < B*(q:ℝ)^4 := by
  have hx : (p:ℝ)+1 ≤ q := by exact_mod_cast (show p+1 ≤ q from hpq)
  have hq' := hq.pos
  have hs := (prime_separation hp hq hpq).trans (le_abs_self _)
  have hd := (div_le_iff₀ (by positivity)).mp hs
  have hl : (q:ℝ)^4 ≤ (M:ℝ)^4 := by gcongr
  constructor
  · rw [mul_comm] at h
    exact (hd.trans (mul_le_mul_of_nonneg_left hl (abs_nonneg _))).trans_lt h
  have hu : 1 ≤ |coefficient p - coefficient q| * (q:ℝ)^4 := by linarith
  calc
    _ ≤ (M:ℝ)^4 * (|coefficient p - coefficient q| * (q:ℝ)^4) :=
      le_mul_of_one_le_right (by positivity) hu
    _ < _ := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right h (by positivity)

theorem prime_shift_power (hp : p.Prime) : IsPrimePow p :=
  (isPrimePow_nat_iff p).mpr ⟨p,1,hp,one_pos,pow_one p⟩

/-- Infinitely many prime pairs at distance d give arbitrarily close
pairs in this sense as soon as B exceeds 3d. -/
theorem close_of_gap (hd : 0 < d) (hB : 3*(d:ℝ) < B)
    (h : ∃ᶠ p : ℕ in atTop, p.Prime ∧ (p+d).Prime) : ClosePowers B := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨p,hp,hp',hl⟩ := (h.and_eventually
    ((eventually_ge_atTop N).and ((scaled_limit d).eventually (gt_mem_nhds hB)))).exists
  exact ⟨p+d,by omega,p,p+d,prime_shift_power hp.1,prime_shift_power hp.2,by omega,le_rfl,
    (prime_scaled hp.1 hp.2 hd).trans_lt hl⟩

/-- An exact threshold equivalence. The prime gaps need not be
between consecutive primes. -/
theorem close_iff_prime_gaps (B : ℝ) : ClosePowers B ↔
    ∃ d : ℕ, 0 < d ∧ 3*(d:ℝ) < B ∧ ∃ᶠ p : ℕ in atTop, p.Prime ∧ (p+d).Prime := by
  refine ⟨fun h => ?_, fun ⟨_,hd,hB,hf⟩ => close_of_gap hd hB hf⟩
  let S := (range ⌈B⌉₊).filter fun d : ℕ => 0 < d ∧ 3*(d:ℝ) < B
  have hf : ∃ᶠ p : ℕ in atTop, ∃ d ∈ S, p.Prime ∧ (p+d).Prime := by
    apply frequently_atTop.mpr
    intro N
    have ht := tendsto_natCast_atTop_atTop (R := ℝ)
    obtain ⟨M,⟨p,q,hp,hq,hpq,hqM,hb⟩,hl,h₁,h₂⟩ :=
      (Filter.Frequently.and_eventually h ((ht.eventually (eventually_gt_atTop (8*B))).and
        ((ht.eventually (eventually_gt_atTop 1)).and
          (ht.eventually (eventually_gt_atTop (B*(N+B:ℝ)^4)))))).exists
    obtain ⟨hp',hq'⟩ := close_are_prime hp hq (hpq.le.trans hqM) hqM hpq.ne
      (hb.trans (by linarith))
    obtain ⟨hgap,hsize⟩ := close_bound hp' hq' hpq hqM hb
    have hd : (↑(q-p : ℕ):ℝ) < B := by
      rw [Nat.cast_sub hpq.le]
      linarith [show (p:ℝ) < q by exact_mod_cast hpq]
    have hd' : 0 < q-p := by omega
    have hmem : q-p ∈ S := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_ceil.mpr hd),hd',by rwa [Nat.cast_sub hpq.le]⟩
    refine ⟨p,?_,q-p,hmem,hp',by rwa [Nat.add_sub_of_le hpq.le]⟩
    by_contra! hN
    have hB : 0 ≤ B := (Nat.cast_nonneg _).trans hd.le
    have hqB : (q:ℝ) ≤ N+B := by
      rw [Nat.cast_sub hpq.le] at hd
      linarith [Nat.cast_le (α := ℝ) |>.mpr hN.le]
    have hz : (M:ℝ) ≤ (M:ℝ)^4 := le_self_pow₀ h₁.le (by decide)
    have hw : B*(q:ℝ)^4 ≤ B*(N+B:ℝ)^4 := by gcongr
    exact h₂.not_ge (hz.trans (hsize.le.trans hw))
  obtain ⟨d,hd,hf'⟩ := (frequently_exists_finset S).mp hf
  exact ⟨d,(mem_filter.mp hd).2.1,(mem_filter.mp hd).2.2,hf'⟩

/-- At threshold 7 the only possible recurring prime gap is two. -/
theorem close_iff_twins : ClosePowers 7 ↔
    ∃ᶠ p : ℕ in atTop, p.Prime ∧ (p+2).Prime := by
  rw [close_iff_prime_gaps]
  refine ⟨fun ⟨d,hd,hB,h⟩ => ?_,fun h => ⟨2,by decide,by norm_num,h⟩⟩
  have hd' : 3*d < 7 := by exact_mod_cast hB
  obtain ⟨p,hp,ha,hb⟩ := frequently_atTop.mp h 3
  obtain ⟨x,hx⟩ := ha.odd_of_ne_two (by omega)
  obtain ⟨y,hy⟩ := hb.odd_of_ne_two (by omega)
  rwa [show d = 2 by omega] at h

end NumberTheory.Correlations
