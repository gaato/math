module

public import NumberTheory.Counting.Smooth
public import NumberTheory.FixedPrimes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting adjacent integers with large parts at small primes

At fixed cutoff there are subpolynomially many choices for the two
parts. For each choice the solutions form a single progression, even
when the modulus exceeds the length of the interval being counted.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.FixedPrimes

open Real Filter Finset Rankin

variable {k N u v n m : ℕ} {w ε : ℝ}

theorem few_smooth (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((smooth k (2*N)).card:ℝ) ≤ exp (ε * log N) := by
  have hm : Removes (fun _ => True) (fun _ => 1) := fun p _ =>
    ⟨Nat.one_pos,fun _ _ hd => ⟨by simpa, trivial⟩⟩
  have hs : PrimeSet (primesBelow k) := fun _ h => (mem_primesBelow.mp h).2
  let C := ∑ p ∈ primesBelow k, loss (log p * (ε/2))
  have he : 0 < ε / 2 := by positivity
  have ht := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop he
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop
    (log 2 * (ε/2) + C))] with N hn hu
  refine (card_bound hm hs he (show 0 < 2*N by positivity) (Subset.refl _)).trans ?_
  simp only [Nat.cast_one,one_mul,Nat.cast_mul,Nat.cast_ofNat]
  rw [exp_le_exp,log_mul (by norm_num) (by positivity)]
  change (log 2 + log N) * (ε/2) + C ≤ _
  change log 2 * (ε/2) + C ≤ ε/2 * log N at hu
  linarith only [hu]

private theorem separated (hu : u ∣ n) (hv : v ∣ n+1) (hu' : u ∣ m) (hv' : v ∣ m+1)
    (h : n < m) (hp : 0 < u*v) : n/(u*v) < m/(u*v) := by
  have hc : u.Coprime v := Nat.Coprime.of_dvd hu hv (Nat.coprime_self_add_right.mpr
    (Nat.coprime_one_right n))
  have hd : v ∣ m-n := by simpa using Nat.dvd_sub hv' hv
  have hs := Nat.le_of_dvd (Nat.sub_pos_of_lt h)
    (hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hu' hu) hd)
  refine (Nat.le_div_iff_mul_le hp).mpr ?_
  rw [Nat.succ_mul,Nat.mul_comm (n/(u*v))]
  have := Nat.mul_div_le n (u*v)
  omega

private theorem index_bound (hn : n ≤ 2*N) (hN : 0 < N) (hu : 0 < u) (hv : 0 < v)
    (hw : w * log N ≤ log u + log v) :
    n / (u*v) ≤ ⌊2 * exp (max 0 (1-w) * log N)⌋₊ := by
  have hs : (N:ℝ) / ↑(u*v : ℕ) ≤ exp (max 0 (1-w) * log N) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_exp,
      log_div (by positivity) (by positivity),Nat.cast_mul,log_mul (by positivity) (by positivity)]
    exact le_trans (by linarith only [hw] : log N - (log u + log v) ≤ (1-w)*log N)
      (mul_le_mul_of_nonneg_right (le_max_right ..) (log_natCast_nonneg _))
  apply Nat.le_floor
  refine Nat.cast_div_le.trans ?_
  have hn' : (n:ℝ) ≤ 2 * N := by exact_mod_cast hn
  refine (div_le_div_of_nonneg_right hn' (Nat.cast_nonneg _)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

private theorem encode {S : Finset ℕ} (hN : 0 < N)
    (h : ∀ n ∈ S, N ≤ n ∧ n < 2*N ∧ ∃ u v, u ∣ n ∧ v ∣ n+1 ∧ Below k u ∧
      Below k v ∧ w * log N ≤ log u + log v) :
    S.card ≤ (smooth k (2*N)).card * (smooth k (2*N)).card *
      (⌊2 * exp (max 0 (1-w) * log N)⌋₊ + 1) := by
  classical
  choose! u v hd using fun n hn => (h n hn).2.2
  let s := smooth k (2*N)
  let T := ⌊2 * exp (max 0 (1-w) * log N)⌋₊
  let f (n : ℕ) := ((u n,v n), n/(u n*v n))
  suffices S.card ≤ ((s ×ˢ s) ×ˢ range (T+1)).card by
    simpa only [card_product,card_range] using this
  apply card_le_card_of_injOn f
  · intro n hn
    obtain ⟨hl,hr,_⟩ := h n hn
    obtain ⟨h₁,h₂,hu,hv,hc⟩ := hd n hn
    have hp := hN.trans_le hl
    have hu' := Nat.pos_of_dvd_of_pos h₁ hp
    have hv' := Nat.pos_of_dvd_of_pos h₂ (Nat.succ_pos n)
    simp only [SetLike.mem_coe,mem_product,mem_range,Nat.lt_succ_iff,f,s,T,mem_smooth]
    exact ⟨⟨⟨hu',(Nat.le_of_dvd hp h₁).trans hr.le,hu⟩,
      ⟨hv',(Nat.le_of_dvd (Nat.succ_pos n) h₂).trans hr,hv⟩⟩,
      index_bound hr.le hN hu' hv' hc⟩
  intro n hn m hm he
  obtain ⟨hn₁,hn₂,_⟩ := hd n hn
  obtain ⟨hm₁,hm₂,_⟩ := hd m hm
  have hp := Nat.mul_pos (Nat.pos_of_dvd_of_pos hn₁ (hN.trans_le (h n hn).1))
    (Nat.pos_of_dvd_of_pos hn₂ (Nat.succ_pos n))
  simp only [f,Prod.mk.injEq] at he
  rw [← he.1.1] at hm₁
  rw [← he.1.2] at hm₂
  have eq := he.2
  rw [← he.1.1,← he.1.2] at eq
  exact le_antisymm (le_of_not_gt (fun hlt => (separated hm₁ hm₂ hn₁ hn₂ hlt hp).ne eq.symm))
    (le_of_not_gt (fun hlt => (separated hn₁ hn₂ hm₁ hm₂ hlt hp).ne eq))

/-- An exponent w of small-prime mass leaves at most exponent max(0,1-w)
for the number of possible starting points of consecutive pairs. -/
theorem count_upper (k : ℕ) (w : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ n ∈ S, N ≤ n ∧ n < 2*N ∧ ∃ u v, u ∣ n ∧ v ∣ n+1 ∧ Below k u ∧
        Below k v ∧ w * log N ≤ log u + log v) →
      log (S.card + 1 : ℝ) ≤ (max 0 (1-w) + ε) * log N := by
  let δ := ε/3
  have hd : 0 < δ := by unfold δ; positivity
  have ht := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hd
  filter_upwards [eventually_gt_atTop 0,few_smooth k hd,
    ht.eventually (eventually_ge_atTop (log 4))] with N hN hs he
  intro S h
  let a := exp (δ * log N)
  let b := exp (max 0 (1-w) * log N)
  have ha : 4 ≤ a := (log_le_iff_le_exp (by norm_num)).mp he
  have hb : 1 ≤ b := one_le_exp (mul_nonneg (le_max_left ..) (log_natCast_nonneg _))
  have hq : (↑⌊2*b⌋₊:ℝ) + 1 ≤ 3*b := by
    linarith only [Nat.floor_le (by linarith : 0 ≤ 2*b),hb]
  have hc : (S.card:ℝ) ≤ a * a * (3*b) := by
    have hu := (Nat.cast_le (α := ℝ)).mpr (encode hN h)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hu
    exact hu.trans (mul_le_mul (mul_self_le_mul_self (by positivity) hs) hq
      (by positivity) (by positivity))
  have hlo : 1 ≤ a*a*b :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) hb
  have hv := mul_le_mul_of_nonneg_right ha (show 0 ≤ a*a*b by linarith)
  rw [log_le_iff_le_exp (by positivity)]
  rw [show (max 0 (1-w)+ε)*log N =
      δ*log N + δ*log N + δ*log N + max 0 (1-w)*log N by unfold δ; ring,
    exp_add,exp_add,exp_add]
  change _ ≤ a*a*a*b
  linarith only [hc,hlo,hv]

end NumberTheory.FixedPrimes
