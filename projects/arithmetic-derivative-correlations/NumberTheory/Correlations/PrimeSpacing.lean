module

public import NumberTheory.Correlations.CompositePowers
import NumberTheory.PrimePairs.Counts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# How closely can prime shifts agree?

On primes the spacing is at least of order M⁻⁴. Packing the primes
between M/2 and M into their common range of coefficients shows that
a logarithmic factor is all that separates this from the converse.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations
open Finset Real Filter Topology

variable {p q M : ℕ}

/-- The prime increments in the upper half lie in an interval of
length 24/M³. -/
theorem upper_half (hp : p.Prime) (hl : (M:ℝ)/2 < p) :
    0 ≤ (coefficient p - coefficient 1)*(M:ℝ)^3 ∧
      (coefficient p - coefficient 1)*(M:ℝ)^3 ≤ 24 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp'' : 0 < (p:ℝ)-1 := by linarith
  have hn := hp.pos
  rw [prime_shift hp]
  refine ⟨by positivity,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have h₁ : (M:ℝ)^3 ≤ (2*(p:ℝ))^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have h₂ : (p:ℝ) + 1 ≤ 3*((p:ℝ)-1) := by linarith
  exact (mul_le_mul h₂ h₁ (by positivity) (by positivity)).trans_eq (by ring)

open NumberTheory.PrimePairs

private def largePrimes (M : ℕ) :=
  primes 1 1 (1*(M:ℝ)) \ primes 1 1 (1/2*(M:ℝ))

private theorem mem_large {p M : ℕ} (hp : p ∈ largePrimes M) :
    p.Prime ∧ (M:ℝ)/2 < p ∧ p ≤ M := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  obtain ⟨h₁,h₂,h₃⟩ := (mem_primes (by positivity)).mp ha
  rw [one_mul] at h₃
  refine ⟨h₁,lt_of_not_ge (fun h => hb ?_),Nat.cast_le.mp h₃⟩
  exact (mem_primes (by positivity)).mpr ⟨h₁,h₂,by linarith⟩

private theorem many :
    ∀ᶠ M : ℕ in atTop, 1 < (largePrimes M).card ∧
      (M:ℝ) < 4*(largePrimes M).card*log M := by
  have ht (u : ℝ) (hu : 0 ≤ u) :=
    (primeCount_limit (m := 1) (a := 1) (by decide) (by decide) hu).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (ht 1 (by norm_num)).sub (ht (1/2) (by norm_num))
  simp only [Nat.totient_one,Nat.cast_one,div_one] at h
  have hz := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,h.eventually (lt_mem_nhds
    (by norm_num : (1:ℝ)/4 < 1-1/2)),hz.eventually (gt_mem_nhds
      (by norm_num : (0:ℝ)<1/4))] with M hm ha hb
  have hu : (1:ℝ)/4 < (largePrimes M).card*(log M/(M:ℝ)) := by
    have hs := primes_mono 1 1 (show 1/2*(M:ℝ) ≤ 1*(M:ℝ) by
      apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    rw [largePrimes,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),sub_mul]
    exact ha
  have hl : log M/(M:ℝ) < 1/4 := hb
  constructor
  · by_contra! he
    have he' : ((largePrimes M).card:ℝ) ≤ 1 := by exact_mod_cast he
    exact hu.not_ge ((mul_le_of_le_one_left
      (div_nonneg (log_natCast_nonneg M) (by positivity)) he').trans hl.le)
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity)] at hu
  linarith

private theorem pack (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 24)
    (hs : 1 < S.card) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ |f p - f q| * S.card < 64 := by
  let u (p) := f p * ((S.card:ℝ) - 1) / 32
  let v (p) := ⌊u p⌋₊
  have hp : (1:ℝ) < S.card := by exact_mod_cast hs
  have hu (p) (h : p ∈ S) : 0 ≤ u p := by
    exact div_nonneg (mul_nonneg (hf p h).1 (by linarith)) (by norm_num)
  have hm : Set.MapsTo v (S : Set ℕ) (range (S.card-1) : Set ℕ) := by
    intro p h
    apply mem_range.mpr
    dsimp only [v]
    rw [Nat.floor_lt (hu p h),Nat.cast_sub hs.le,Nat.cast_one]
    dsimp only [u]
    linarith only [hp,mul_le_mul_of_nonneg_right (hf p h).2 (sub_nonneg.mpr hp.le)]
  obtain ⟨p,hp',q,hq',hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [card_range]; omega) hm
  refine ⟨p,hp',q,hq',hne,?_⟩
  have hv (p q) (hq : q ∈ S) (h : v p = v q) : u p < u q + 1 := by
    have hh : u p < (v p:ℝ) + 1 := Nat.lt_floor_add_one _
    rw [h] at hh
    exact hh.trans_le (by gcongr; exact Nat.floor_le (hu q hq))
  have hw : |u p - u q| < 1 :=
    abs_lt.mpr ⟨by linarith only [hv q p hp' he.symm],by linarith only [hv p q hq' he]⟩
  dsimp only [u] at hw
  rw [← sub_div,← sub_mul,abs_div,abs_mul,abs_of_pos (sub_pos.mpr hp),
    abs_of_pos (by norm_num : (0:ℝ)<32)] at hw
  have h₂ : (2:ℝ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
  linarith only [hw,mul_le_mul_of_nonneg_left h₂ (abs_nonneg (f p - f q))]

/-- For every large M one pair of primes above M/2 agrees to within
256 log M/M⁴. This is also an upper bound on the least separation
when composite shifts are allowed. -/
theorem close_primes :
    ∀ᶠ M : ℕ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ M < 2*p ∧ p < q ∧ q ≤ M ∧
      |coefficient p - coefficient q| < 256 * log M / (M:ℝ)^4 := by
  filter_upwards [eventually_gt_atTop 1,many] with M hm h
  have hM : (1:ℝ) < M := by exact_mod_cast hm
  have hpos : (0:ℝ) < M := zero_lt_one.trans hM
  let f (p) := (coefficient p - coefficient 1)*(M:ℝ)^3
  have hS (p) (hp : p ∈ largePrimes M) : 0 ≤ f p ∧ f p ≤ 24 :=
    upper_half (mem_large hp).1 (mem_large hp).2.1
  obtain ⟨p,hp,q,hq,hne,hl⟩ := pack _ f hS h.1
  have ht : |coefficient p - coefficient q| < 256 * log M / (M:ℝ)^4 := by
    dsimp only [f] at hl
    rw [← sub_mul,sub_sub_sub_cancel_right,abs_mul,abs_of_pos (by positivity :
      0 < (M:ℝ)^3)] at hl
    rw [lt_div_iff₀ (by positivity)]
    calc
      _ ≤ |coefficient p - coefficient q| * (M:ℝ)^3 *
          (4*(largePrimes M).card*log M) := by
        rw [show (M:ℝ)^4 = (M:ℝ)^3 * M by ring,← mul_assoc]
        exact mul_le_mul_of_nonneg_left h.2.le (by positivity)
      _ < _ := by linarith only [mul_lt_mul_of_pos_right hl (log_pos hM)]
  obtain ⟨hp,hp',hpm⟩ := mem_large hp
  obtain ⟨hq,hq',hqm⟩ := mem_large hq
  rcases hne.lt_or_gt with hlt|hlt
  · exact ⟨p,q,hp,hq,by exact_mod_cast (by linarith : (M:ℝ) < 2*p),hlt,hqm,ht⟩
  rw [abs_sub_comm] at ht
  exact ⟨q,p,hq,hp,by exact_mod_cast (by linarith : (M:ℝ) < 2*q),hlt,hpm,ht⟩

/-- Even if the shift is known to be prime, an error budget of
128 log M/M⁴ can be ambiguous. One and the same measurement is
consistent with two different primes in the upper half. -/
theorem ambiguous_observation :
    ∀ᶠ M : ℕ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ M < 2*p ∧ p < q ∧ q ≤ M ∧
      ∃ x : ℝ, |x - coefficient p| < 128 * log M / (M:ℝ)^4 ∧
        |x - coefficient q| < 128 * log M / (M:ℝ)^4 := by
  filter_upwards [close_primes] with M h
  obtain ⟨p,q,hp,hq,hM,hpq,hqM,hd⟩ := h
  refine ⟨p,q,hp,hq,hM,hpq,hqM,(coefficient p+coefficient q)/2,?_⟩
  rw [show (coefficient p+coefficient q)/2 - coefficient p =
      -((coefficient p-coefficient q)/2) by ring,abs_neg,
    show (coefficient p+coefficient q)/2 - coefficient q =
      (coefficient p-coefficient q)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [show 256 * log M / (M:ℝ)^4 = 2 * (128 * log M / (M:ℝ)^4) by ring] at hd
  constructor <;> linarith only [hd]

/-- Eventually, even one composite prime power rules out minimizing
the distance over the prime powers up to M. -/
theorem primes_beat_composites :
    ∀ᶠ M : ℕ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ M < 2*p ∧ p < q ∧ q ≤ M ∧
      ∀ a b : ℕ, IsPrimePow a → IsPrimePow b → a ≤ M → b ≤ M → a ≠ b →
      ¬(a.Prime ∧ b.Prime) → |coefficient p - coefficient q| < |coefficient a - coefficient b| := by
  have hz := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [close_primes,eventually_gt_atTop 0,
    hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2048))] with M h hm hlog
  obtain ⟨p,q,hp,hq,hM,hpq,hqM,hd⟩ := h
  refine ⟨p,q,hp,hq,hM,hpq,hqM,fun a b ha hb haM hbM hne hc =>
    hd.trans_le (le_trans ?_ (composite_separation ha hb haM hbM hne hc))⟩
  change log M / (M:ℝ) < 1/2048 at hlog
  rw [div_lt_iff₀ (by positivity)] at hlog
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right hlog (by positivity : (0:ℝ) < (M:ℝ)^3)]

end NumberTheory.Correlations
