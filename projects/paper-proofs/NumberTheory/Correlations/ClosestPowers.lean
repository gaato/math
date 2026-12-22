module

public import NumberTheory.Correlations.PrimeGaps
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The closest pair of prime powers at every cutoff

All positive spacings between prime powers are distinct. For M ≥ 5 the
closest pair is made of consecutive primes. Only M = 4 forces a composite.
The uniform assertion uses Bertrand's postulate and a few explicit pairs.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations
open Finset

variable {a b c d M p q : ℕ}

private theorem signed_powers (ha : IsPrimePow a) (hb : IsPrimePow b)
    (hc : IsPrimePow c) (hd : IsPrimePow d) (hne : a ≠ b)
    (h : coefficient a - coefficient b = coefficient c - coefficient d) :
    a = c ∧ b = d := by
  have he := power_sum_injective (A := a ::ₘ d ::ₘ 0) (B := c ::ₘ b ::ₘ 0)
    (by simp [ha,hd]) (by simp [hc,hb])
    (fun _ _ _ hp => by simpa using (Nat.mem_primeFactors.mp hp).1.two_le)
    (by simp) (by simp; linarith)
  have hx : a = c ∨ a = b := by
    have hh : a ∈ c ::ₘ b ::ₘ (0 : Multiset ℕ) := he ▸ Multiset.mem_cons_self ..
    simpa using hh
  obtain rfl := hx.resolve_right hne
  simp at he
  exact ⟨rfl,he.symm⟩

/-- Prime powers form a Sidon set under the correlation map. -/
theorem power_spacing_injective (ha : IsPrimePow a) (hb : IsPrimePow b)
    (hc : IsPrimePow c) (hd : IsPrimePow d) (hab : a < b) (hcd : c < d)
    (h : |coefficient a - coefficient b| = |coefficient c - coefficient d|) :
    a = c ∧ b = d := by
  rcases abs_eq_abs.mp h with h|h
  · exact signed_powers ha hb hc hd hab.ne h
  · rw [neg_sub] at h
    obtain ⟨rfl,rfl⟩ := signed_powers ha hb hd hc hab.ne h
    omega

private theorem decreasing (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    coefficient q < coefficient p := by
  have hreal : (p:ℝ) < q := by exact_mod_cast hlt
  have hq0 := hq.pos
  have ht := sub_pos.mpr hreal
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) (prime_separation hp hq hlt))

private theorem small_pair (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    |coefficient p - coefficient q| =
      ((p:ℝ)+1)/((p-1:ℝ)*(p:ℝ)^3) - ((q:ℝ)+1)/((q-1:ℝ)*(q:ℝ)^3) := by
  rw [abs_of_pos (sub_pos.mpr (decreasing hp hq hlt)),← prime_shift hp,← prime_shift hq]
  ring

private theorem bertrand_pair (hm : 96 ≤ M) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ M ∧
      |coefficient p - coefficient q| < 1/(M:ℝ)^2 := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (M/4) (by omega)
  obtain ⟨q,hq,hr,hv⟩ := Nat.exists_prime_lt_and_le_two_mul (M/2) (by omega)
  have hpq : p < q := by omega
  refine ⟨p,q,hp,hq,hpq,by omega,?_⟩
  have hx : (5:ℝ) ≤ p := by exact_mod_cast (by omega : 5 ≤ p)
  have hy : (96:ℝ) ≤ M := by exact_mod_cast hm
  have hz : (M:ℝ) < 4*p := by exact_mod_cast (by omega : M < 4*p)
  have hq' := coefficient_strict (one_dvd q) hq.one_lt.ne
  rw [abs_of_pos (sub_pos.mpr (decreasing hp hq hpq))]
  apply lt_trans (sub_lt_sub_left hq' (coefficient p))
  rw [prime_shift hp]
  have h0 : 0 < (p:ℝ)-1 := by linarith
  have hx' : (0:ℝ) < p := by linarith
  have hM : (0:ℝ) < M := by linarith
  have h₁ : (p:ℝ)+1 ≤ (3/2)*((p:ℝ)-1) := by linarith
  have h₂ := pow_lt_pow_left₀ hz hM.le (by decide : 3 ≠ 0)
  have h₃ : (3/2)*(M:ℝ)^2 < (p:ℝ)^3 := by
    linarith only [h₂,mul_le_mul_of_nonneg_right hy (sq_nonneg (M:ℝ))]
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans_lt ?_
  linarith only [mul_lt_mul_of_pos_left h₃ h0]

private theorem gap_interval (hp : p.Prime) (hq : q.Prime) (hlt : p < q) {B : ℕ}
    (hb : ((p:ℝ)+1)/((p-1:ℝ)*(p:ℝ)^3) - ((q:ℝ)+1)/((q-1:ℝ)*(q:ℝ)^3) < 1/(B:ℝ)^2)
    (hm : q ≤ M) (hu : M ≤ B) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ M ∧
      |coefficient p - coefficient q| < 1/(M:ℝ)^2 := by
  have hM := hq.pos.trans_le hm
  refine ⟨p,q,hp,hq,hlt,hm,?_⟩
  rw [small_pair hp hq hlt]
  exact hb.trans_le (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) _))

private theorem composite_six (hc : CompositePair M a b) (hm : M ≤ 6) :
    1/8 < |coefficient a - coefficient b| := by
  rcases hc.split with ⟨p,hp,hpM,h⟩|⟨p,e,f,hp,he,hef,rfl,rfl⟩
  · have hp2 : p = 2 := by nlinarith [hp.two_le]
    subst p
    norm_num at h
    exact h
  have hf : p^f ≤ 6 := hc.le.trans hm
  have hp2 : p = 2 := by
    have := (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ f)).trans hf
    nlinarith [hp.two_le]
  subst p
  have hf' : f < 3 := lt_of_not_ge fun h =>
    (by decide : ¬(2:ℕ)^3 ≤ 6) ((Nat.pow_le_pow_right (by decide) h).trans hf)
  rw [show f = 2 by omega,show e = 1 by omega,pow_one,square_increment Nat.prime_two,gain]
  norm_num

private theorem primes_better (hm : 5 ≤ M) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ M ∧
      ∀ a b, CompositePair M a b →
        |coefficient p - coefficient q| < |coefficient a - coefficient b| := by
  by_cases hs : M ≤ 6
  · refine ⟨3,5,Nat.prime_three,by decide,by decide,hm,fun a b h => ?_⟩
    rw [small_pair Nat.prime_three (by decide : Nat.Prime 5) (by decide)]
    exact lt_trans (by norm_num) (composite_six h hs)
  have good : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ M ∧
      |coefficient p - coefficient q| < 1/(M:ℝ)^2 := by
    by_cases h₁ : M ≤ 10
    · exact gap_interval (p := 5) (q := 7) (by decide) (by decide) (by decide)
        (by norm_num) (by omega) h₁
    by_cases h₂ : M ≤ 18
    · exact gap_interval (p := 7) (q := 11) (by decide) (by decide) (by decide)
        (by norm_num) (by omega) h₂
    by_cases h₃ : M ≤ 95
    · exact gap_interval (p := 17) (q := 19) (by decide) (by decide) (by decide)
        (by norm_num) (by omega) h₃
    exact bertrand_pair (by omega)
  obtain ⟨p,q,hp,hq,hlt,hqM,hg⟩ := good
  exact ⟨p,q,hp,hq,hlt,hqM,fun _ _ h => hg.trans h.strict⟩

private theorem minimum_pair (f : ℕ → ℕ → ℝ) {u v M : ℕ}
    (hu : u.Prime) (hv : v.Prime) (huv : u < v) (hvM : v ≤ M) :
    ∃ p q, IsPrimePow p ∧ IsPrimePow q ∧ p < q ∧ q ≤ M ∧
      ∀ a b, IsPrimePow a → IsPrimePow b → a < b → b ≤ M → f p q ≤ f a b := by
  classical
  let S := ((Iic M) ×ˢ (Iic M)).filter fun z : ℕ × ℕ =>
    IsPrimePow z.1 ∧ IsPrimePow z.2 ∧ z.1 < z.2
  have mem {a b : ℕ} (ha : IsPrimePow a) (hb : IsPrimePow b) (hab : a < b) (hbM : b ≤ M) :
      (a,b) ∈ S := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Iic.mpr (hab.le.trans hbM),mem_Iic.mpr hbM⟩,ha,hb,hab⟩
  have huv' := mem (prime_shift_power hu) (prime_shift_power hv) huv hvM
  obtain ⟨⟨p,q⟩,hpq,hmin⟩ := S.exists_min_image
    (fun z => f z.1 z.2) ⟨_,huv'⟩
  obtain ⟨hl,hp,hq,hlt⟩ := mem_filter.mp hpq
  have hqM : q ≤ M := mem_Iic.mp (mem_product.mp hl).2
  refine ⟨p,q,hp,hq,hlt,hqM,?_⟩
  intro a b ha hb hab hbM
  exact hmin (a,b) (mem ha hb hab hbM)

/-- The minimizing pair of prime powers is unique and consists of
consecutive primes at every cutoff from five on. -/
theorem closest_powers (hm : 5 ≤ M) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ M ∧
      (∀ r : ℕ, p < r → r < q → ¬r.Prime) ∧
      ∀ a b, IsPrimePow a → IsPrimePow b → a < b → b ≤ M → (a ≠ p ∨ b ≠ q) →
        |coefficient p - coefficient q| < |coefficient a - coefficient b| := by
  obtain ⟨u,v,hu,hv,huv,hvM,better⟩ := primes_better hm
  obtain ⟨p,q,hp,hq,hlt,hqM,hmin⟩ :=
    minimum_pair (fun a b => |coefficient a - coefficient b|) hu hv huv hvM
  have both : p.Prime ∧ q.Prime := by
    by_contra h
    exact (better p q ⟨hp,hq,hlt,hqM,h⟩).not_ge
      (hmin u v (prime_shift_power hu) (prime_shift_power hv) huv hvM)
  refine ⟨p,q,both.1,both.2,hlt,hqM,?_,?_⟩
  · intro r hpr hrq hr
    have h := hmin p r hp (prime_shift_power hr) hpr (hrq.le.trans hqM)
    rw [abs_of_pos (sub_pos.mpr (decreasing both.1 both.2 hlt)),
      abs_of_pos (sub_pos.mpr (decreasing both.1 hr hpr))] at h
    exact (decreasing hr both.2 hrq).not_ge (by linarith)
  · intro a b ha hb hab hbM hne
    refine lt_of_le_of_ne (hmin a b ha hb hab hbM) fun h => ?_
    obtain ⟨rfl,rfl⟩ := power_spacing_injective hp hq ha hb hlt hab h
    simp at hne

theorem closest_four (ha : IsPrimePow a) (hb : IsPrimePow b) (hab : a < b) (hM : b ≤ 4)
    (hne : a ≠ 2 ∨ b ≠ 4) :
    |coefficient 2 - coefficient 4| < |coefficient a - coefficient b| := by
  have hx := ha.one_lt
  have hz : coefficient 4 - coefficient 2 = 3/16 := by
    rw [show 4 = (2:ℕ)*2 by decide,prime_increment Nat.prime_two (by decide : 2 ≠ 0),
      Nat.prime_two.factorization_self,gain]
    norm_num
  have hy := prime_shift Nat.prime_two
  have hu := prime_shift Nat.prime_three
  norm_num at hy hu
  rw [abs_of_neg (by linarith)]
  rcases (show a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 4 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

end NumberTheory.Correlations
