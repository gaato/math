module

public import NumberTheory.Distribution.DyadicGaps.Atomic
public import NumberTheory.Distribution.Moving.Links
import NumberTheory.Distribution.Moving.Approximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing the restriction to a fixed subgrid

Convergence of each pattern count at each fixed dyadic resolution
suffices for convergence of the full gap law.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps

open Finset Filter Topology Moving

variable {s : ℕ → Finset ℕ} {θ u : ℝ} {X k : ℕ → ℕ}

/-- A grid with step 2^(k-j) approximates every frequency, with
relative error O(2^(-j)) uniformly in the length of the gap. -/
theorem Concentrated.link_approx (h : Concentrated s θ) (ht : θ < 1)
    (hx : Tendsto X atTop atTop) (hk : Tendsto k atTop atTop) (hu : 0 < u)
    (hr : Tendsto (fun n => (2:ℝ)^(k n)/(X n:ℝ)^θ) atTop (𝓝 u))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ n in atTop, ∀ l : ℕ,
      |frequency (s (X n)) (k n) ((l:ℚ)/2^j) -
        (links (s (X n)) (2^(k n-j)) l).card / ((starts (s (X n))).card:ℝ)| ≤ ε := by
  have ht' := (h.card_top ht).comp hx
  obtain ⟨C,hc,hs⟩ := h
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop (8*C*u/ε))] with j hj
  rw [div_le_iff₀ he] at hj
  filter_upwards [hx.eventually hs,hx.eventually (eventually_gt_atTop 0),
    hk.eventually (eventually_ge_atTop j), ht'.eventually (eventually_ge_atTop 2),
    hr.eventually (gt_mem_nhds (show u < 2*u by linarith))] with n hn hX hjn hn' hrn l
  change (2:ℝ) ≤ (s (X n)).card at hn'
  have ht : 2 ≤ (s (X n)).card := by exact_mod_cast hn'
  let S := s (X n)
  have hp : 0 < ((starts S).card:ℝ) := by
    exact_mod_cast (show 0 < (starts S).card by unfold S; rw [card_starts]; omega)
  have hcard : (S.card:ℝ) ≤ 2*(starts S).card := by
    exact_mod_cast (show S.card ≤ 2*(starts S).card by unfold S; rw [card_starts]; omega)
  have herr := link_error S (k n-j) j l
  rw [Nat.sub_add_cancel hjn] at herr
  apply herr.trans
  have hv := Real.rpow_pos_of_pos (show (0:ℝ) < X n by positivity) θ
  have hq : (4:ℝ)*C*2^(k n-j) ≤ ε * (X n:ℝ)^θ := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ)<2^j by positivity)).mp
    rw [mul_assoc (4*C),← pow_add,Nat.sub_add_cancel hjn]
    linarith only [mul_le_mul_of_nonneg_right hj hv.le,
      mul_le_mul_of_nonneg_left ((div_lt_iff₀ hv).mp hrn).le hc.le]
  rw [div_le_iff₀ hp]
  apply (mul_le_mul_iff_left₀ hv).mp
  linarith only [hn.2.2 (k n-j),mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) S.card),
    mul_le_mul_of_nonneg_left hcard (mul_pos he hv).le]

theorem Concentrated.of_links (h : Concentrated s θ) (ht : θ < 1)
    (hx : Tendsto X atTop atTop) (hk : Tendsto k atTop atTop) (hu : 0 < u)
    (hr : Tendsto (fun n => (2:ℝ)^(k n)/(X n:ℝ)^θ) atTop (𝓝 u))
    (hlinks : ∀ j l : ℕ, 0 < l → ∃ c : ℝ, Tendsto (fun n =>
      (links (s (X n)) (2^(k n-j)) l).card / ((starts (s (X n))).card:ℝ)) atTop (𝓝 c)) :
    ∃ p, AtomicLimit s θ X k u p := by
  have hlim (d : ℚ) :
      ∃ c : ℝ, Tendsto (fun n => frequency (s (X n)) (k n) d) atTop (𝓝 c) := by
    by_cases hdy : ∃ i v : ℕ, 0 < v ∧ d = (v:ℚ)/2^i
    · obtain ⟨i,v,hv,rfl⟩ := hdy
      apply limit_of_approx
      intro ε he
      obtain ⟨j,hj,hij⟩ := ((h.link_approx ht hx hk hu hr he).and (eventually_ge_atTop i)).exists
      let l := v*2^(j-i)
      have heq : (l:ℚ)/2^j = (v:ℚ)/2^i := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        unfold l
        rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← pow_add,Nat.sub_add_cancel hij]
      obtain ⟨c,hc⟩ := hlinks j l (by unfold l; positivity)
      exact ⟨_,c,hc,hj.mono fun n hn => by rw [← heq]; exact hn l⟩
    refine ⟨0,tendsto_const_nhds.congr fun n => ?_⟩
    have hn (i : ℕ) (hi : i ∈ starts (s (X n))) :
        ¬(gap (s (X n)) i:ℚ) / 2^(k n) = d :=
      fun h => hdy ⟨_,_,Nat.sub_pos_of_lt (following_spec hi).2.1,h.symm⟩
    rw [frequency,filter_eq_empty_iff.mpr hn,card_empty,Nat.cast_zero,zero_div]
  choose p hp using hlim
  exact ⟨p,h.of_pointwise ht hx hk hu hr hp⟩

end NumberTheory.Distribution.DyadicGaps
