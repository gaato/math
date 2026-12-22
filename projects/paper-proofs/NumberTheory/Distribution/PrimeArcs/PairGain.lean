module

public import NumberTheory.Distribution.PrimeArcs.PairAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A lower bound for the difference in pair probabilities

At threshold L the event at two has probability proportional to 4^(-L).
The event at three has probability at least a constant times 27^(-L).
Their product is the scale needed for the gap comparison.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs.Pair

open Finset Filter

private theorem exact_two {k N : ℕ} (hk : k < N) :
    avg (2^N) (fun n => bit (cap N 2 (n+2) = k)) = 1/(2:ℝ)^(k+1) := by
  have hv (i : ℕ) (hi : i ≤ N) :
      avg (2^N) (fun n => bit (i ≤ cap N 2 (n+2))) = 1/(2:ℝ)^i := by
    simpa only [one_mul,Nat.cast_ofNat] using
      avg_level (by decide : 0 < 2) (Nat.coprime_one_right _) hi 2
  have h (j : ℕ) : bit (j = k) = bit (k ≤ j) - bit (k+1 ≤ j) := by
    rcases lt_trichotomy j k with h|h|h
    · rw [bit_no h.ne,bit_no h.not_ge,bit_no (by omega : ¬ k+1 ≤ j),sub_zero]
    · rw [h,bit_yes rfl,bit_yes le_rfl,bit_no (by omega : ¬k+1 ≤ k),sub_zero]
    rw [bit_no h.ne',bit_yes h.le,bit_yes (show k+1 ≤ j from h),sub_self]
  simp_rw [h]
  rw [avg_sub,hv k hk.le,hv (k+1) hk,pow_succ]
  ring

private theorem rows {k N : ℕ} (hk : 0 < k) {i : ℕ} (h : cap N 2 (i+2) = k)
    (T : ℝ) : row N T i = -T ∧ row N T (i+1) = (k:ℝ)/2-T := by
  have h₂ : 2 ∣ i+2 := (dvd_pow_self _ (by omega : cap N 2 (i+2) ≠ 0)).trans (cap_dvd ..)
  have h₁ : cap N 2 (i+1) = 0 := by
    by_contra he
    have h₃ : 2 ∣ i+1 := (dvd_pow_self _ he).trans (cap_dvd ..)
    omega
  simp [row,h₁,h,show i+1+1 = i+2 by omega]

theorem gain_uniform {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop, ∃ J : ℕ,
      ∀ {s : Finset ℕ} {E : ℕ → ℕ} {N : ℕ} {T : ℝ},
      3 ∈ s → (∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) → (∀ p ∈ s, E p ≤ N) →
      J ≤ E 3 → (L:ℝ) ≤ T → T ≤ L+2 →
      c / 108^L ≤ avg (modulus N s) (pair β s E N T true) -
        avg (modulus N s) (pair β s E N T false) := by
  obtain ⟨D,hD⟩ := typical_mass
  obtain ⟨m,hm⟩ := exists_nat_gt (max (↑(3*(D+2):ℕ):ℝ) (3*(2*(D:ℝ)+3)/β))
  have hm₀ : 3*(D+2) ≤ m := by exact_mod_cast ((max_lt_iff.mp hm).1.le)
  have hm₁ := (div_lt_iff₀ hβ).mp (max_lt_iff.mp hm).2
  rw [mul_comm _ β] at hm₁
  refine ⟨1/(2^(2*(D+3)+1)*2*3^m),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (D+1)] with L hL
  let k := 2*(L+D+3)
  refine ⟨max (k+1) (3*L+m),?_⟩
  intro s E N T h₃ hs he hj ht hu
  have he₃ := he 3 h₃
  obtain ⟨hk,hj⟩ := max_le_iff.mp hj
  have hkN : k < N := hk.trans he₃
  let t := s.erase 3
  have hs₀ (p) (hp : p ∈ t) : Nat.Prime p ∧ 5 ≤ p := by
    obtain ⟨hn,hs'⟩ := mem_erase.mp hp
    obtain ⟨hp,hp'⟩ := hs p hs'
    have hn' : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    exact ⟨hp,by omega⟩
  have he₀ : ∀ p ∈ t, E p ≤ N := fun p hp => he p (mem_of_mem_erase hp)
  have heq : (1:ℝ)/(2^(2*(D+3)+1)*2*3^m)/108^L =
      1/2^(k+1) * (1/2 * (1/3^(3*L+m))) := by
    rw [show k+1 = 2*L+(2*(D+3)+1) by unfold k; ring,
      pow_add (2:ℝ) (2*L),pow_add (3:ℝ) (3*L),pow_mul (2:ℝ) 2 L,pow_mul (3:ℝ) 3 L,
      show (108:ℝ) = 2^2 * 3^3 by norm_num,mul_pow]
    ring
  rw [pair_avg hs he,pair_avg hs he,← avg_sub,heq,← exact_two hkN,← avg_mul]
  apply avg_mono
  intro n
  by_cases hn : cap N 2 (n+2) = k
  · obtain ⟨h₁,h₂⟩ := rows (by unfold k; omega) hn T
    rw [bit_yes hn,one_mul,h₁,h₂,show (k:ℝ)/2 = L+D+3 by unfold k; push_cast; ring]
    have h := strict_odd hs₀ he₀ hβ hβ' (hD hs₀ he₀ hβ.le hβ')
      hm₀ hm₁ hL ht hu he₃ hj
    rw [show insert 3 t = s from insert_erase h₃] at h
    exact h
  rw [bit_no hn,zero_mul]
  exact sub_nonneg.mpr (swap_all hs he hβ.le _ _)

end NumberTheory.Distribution.PrimeArcs.Pair
