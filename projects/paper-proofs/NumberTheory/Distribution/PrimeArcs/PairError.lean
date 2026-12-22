module

public import NumberTheory.Distribution.PrimeArcs.DyadicCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding the effect of all nonintegral offsets

One extra success in the open unit interval can destroy an integer gap.
A nonintegral pair of successes one unit apart can create an extra gap.
In either event a pair of odd-prime sums has to exceed the same threshold.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs.Pair

open Real Finset

def crowded (s : Finset ℕ) (E : ℕ → ℕ) (L j i u n : ℕ) : Prop :=
  2*(L:ℝ) + (depth j i:ℝ)/2 ≤
    cappedSum s E (2^j*n+i) + cappedSum s E (2^j*n+u)

def penalty (s : Finset ℕ) (E : ℕ → ℕ) (L j n : ℕ) :=
  ∑ i ∈ Ico 1 (2^j), (bit (crowded s E L j i 0 n) + bit (crowded s E L j i (2^j) n) +
    bit (crowded s E L j i (i+2^j) n))

variable {s : Finset ℕ} {N : ℕ} {E : ℕ → ℕ}

theorem avg_odd (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) {f : ℕ → ℝ}
    (hf : ∀ {i j}, i ≡ j [MOD period N s] → f i = f j) :
    avg (modulus N s) f = avg (period N s) f := by
  have h := avg_crt (by positivity) (period_pos N (fun p h => (hs p h).1))
    (odd N hs) (fun _ j => f j) (fun _ _ _ _ h => hf h)
  rwa [avg_const (by positivity : 0 < 2^N)] at h

theorem crowded_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : Finset ℕ} {E : ℕ → ℕ} {N : ℕ},
      (∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) → (∀ p ∈ s, E p ≤ N) →
      ∀ L j i u : ℕ, i ∈ Ico 1 (2^j) → near j i u →
      avg (modulus N s) (fun n => bit (crowded s E L j i u n)) ≤
        C / 256^L * cost ^ depth j i := by
  obtain ⟨C,hC,h⟩ := odd_primes_moment
  refine ⟨C,hC,?_⟩
  intro s E N hs he L j i u hi hu
  obtain ⟨l,hl,h₁⟩ := third_loss hi hu
  have hd (p) (hp : p ∈ s) : p.Coprime (2^j) :=
    ((Nat.coprime_primes (hs p hp).1 Nat.prime_two).mpr
      (by have := (hs p hp).2; omega)).pow_right _
  let t := log 16 * (2*L + (depth j i:ℝ)/2)
  have hb := mul_le_mul_of_nonneg_left (moment_ratio (L := L) h₁) hC.le
  rw [← mul_div_assoc C,← mul_div_assoc C (cost ^ depth j i),
    div_le_iff₀ (exp_pos _),mul_div_right_comm C (cost ^ depth j i)] at hb
  rw [avg_odd hs (by
    intro a b hab
    unfold crowded
    rw [cappedSum_mod he ((hab.mul_left _).add_right i),
      cappedSum_mod he ((hab.mul_left _).add_right u)])]
  apply (mul_le_mul_iff_left₀ (exp_pos t)).mp
  rw [← avg_mul]
  refine le_trans (avg_mono ?_) ((h hs hd he i u l hl).trans hb)
  intro n
  by_cases hn : crowded s E L j i u n
  · rw [bit_yes hn,one_mul]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn (log_nonneg (by norm_num)))
  rw [bit_no hn,zero_mul]
  exact (exp_pos _).le

theorem penalty_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : Finset ℕ} {E : ℕ → ℕ} {N : ℕ},
      (∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) → (∀ p ∈ s, E p ≤ N) →
      ∀ L j : ℕ, avg (modulus N s) (penalty s E L j) ≤ C / 256^L := by
  obtain ⟨C,hC,h⟩ := crowded_bound
  have ht := sub_pos.mpr cost_lt
  refine ⟨3*C*(1/(1-2*cost)),by positivity,?_⟩
  intro s E N hs he L j
  have h' := h hs he L j
  unfold penalty
  rw [avg_sum,mul_div_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (depth_sum j) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [avg_add,avg_add]
  have h₁ := h' i 0 hi (Or.inl rfl)
  have h₂ := h' i (2^j) hi (Or.inr (Or.inl rfl))
  have h₃ := h' i (i+2^j) hi (Or.inr (Or.inr rfl))
  refine le_trans (add_le_add (add_le_add h₁ h₂) h₃) ?_
  exact le_of_eq (by ring)

end NumberTheory.Distribution.PrimeArcs.Pair
