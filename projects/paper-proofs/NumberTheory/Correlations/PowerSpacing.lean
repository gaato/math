module

public import NumberTheory.Correlations.Separation
public import Mathlib.Algebra.IsPrimePow

/-!
# Separation of prime powers

Every power of a smaller prime has a larger coefficient than every
positive power of a larger prime. Bounding the full tail of the
second prime gives a uniform quantitative separation.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations
open Finset Real

variable {p q M : ℕ}

theorem prime_shift (hp : p.Prime) :
    coefficient p - coefficient 1 = ((p:ℝ)+1) / ((p-1:ℝ) * (p:ℝ)^3) := by
  simpa [gain] using prime_increment hp (by decide : 1 ≠ 0)

private theorem scale_lower {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    3*(y-x)/y^4 ≤ 1/x^3 - 1/y^3 := by
  have hy' : 0 < y := hx.trans_le hy
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (y-x)) (show 0 ≤ y^2+2*x*y+3*x^2 by positivity)]

/-- On every pair of prime shifts one gains a factor of their distance. -/
theorem prime_separation (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    3*((q:ℝ)-p)/(q:ℝ)^4 ≤ coefficient p - coefficient q := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hq' : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have hle : (p:ℝ) ≤ q := by exact_mod_cast hlt.le
  have hx := zero_lt_one.trans hp'
  have hy := zero_lt_one.trans hq'
  apply (scale_lower hx hle).trans
  rw [← sub_sub_sub_cancel_right (coefficient p) (coefficient q) (coefficient 1),
    prime_shift hp,prime_shift hq]
  have hd : ((p:ℝ)-1)*(p:ℝ)^3 ≤ ((q:ℝ)-1)*(q:ℝ)^3 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ hx.le hle 3) (by positivity) (by linarith)
  have hl := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (mul_pos (sub_pos.mpr hp') (by positivity)) hd
  have h {x : ℝ} (h : 1 < x) :
      (x+1)/((x-1)*x^3) = 1/x^3 + 2/((x-1)*x^3) := by
    have := sub_pos.mpr h
    have := zero_lt_one.trans h
    field_simp
    ring
  rw [h hp',h hq']
  linarith

private theorem lower_at {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    (y+1)/(y-1)*(1/x^3) ≤ (x+1)/((x-1)*x^3) := by
  have hx' := sub_pos.mpr hx
  have hx₀ := zero_lt_one.trans hx
  have hy := sub_pos.mpr (hx.trans hxy)
  field_simp
  linarith

private theorem strength {x y : ℝ} (hy : 2 ≤ y) (hxy : x + 1 ≤ y) :
    2*(y-x)/y^4 ≤ (y+1)/(y-1)*(3*(y-x)/y^4 - y/(y-1)/y^4) := by
  have hy' : 0 < y := by linarith
  have hy₁ : 0 < y-1 := by linarith
  have hl := mul_nonneg (show 0 ≤ y-x-1 by linarith) (mul_nonneg
    (show 0 ≤ y+5 by linarith) hy₁.le)
  field_simp
  linarith only [hl,hy]

private theorem limit_bound (hq : q.Prime) (f : ℕ) :
    coefficient (q^f) - coefficient 1 ≤
      ((q:ℝ)+1)/(q-1:ℝ)*(1/(q:ℝ)^3 + (q:ℝ)/(q-1:ℝ)/(q:ℝ)^4) := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have hq₁ := sub_pos.mpr hq'
  have hq₀ := hq.pos
  have hs : (q^f).primeFactors ⊆ {q} := by
    intro p hp
    obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hp'))
  rw [coefficient_formula (pow_ne_zero f hq.ne_zero) hs,sum_singleton]
  refine (sub_le_self _ (by unfold remaining; positivity)).trans_eq ?_
  rw [remaining,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hq.one_lt.le]
  push_cast
  field_simp
  ring

/-- Raising the larger prime to any power cannot bridge the gap to
the first power of the smaller prime. -/
theorem bases_separated (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    {e : ℕ} (he : 0 < e) (f : ℕ) :
    2*((q:ℝ)-p)/(q:ℝ)^4 ≤ coefficient (p^e) - coefficient (q^f) := by
  have h₁ : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h₂ : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have h₃ : (p:ℝ) < q := by exact_mod_cast hlt
  have h₄ : (p:ℝ)+1 ≤ q := by exact_mod_cast (show p+1 ≤ q from hlt)
  have h₅ := scale_lower (zero_lt_one.trans h₁) h₃.le
  have hx := lower_at h₁ h₃
  rw [← prime_shift hp] at hx
  have hy := limit_bound hq f
  have hz := coefficient_mono (dvd_pow_self p he.ne')
  have hpos : 0 < ((q:ℝ)+1)/(q-1:ℝ) := div_pos (by positivity) (by linarith)
  apply (strength h₂ h₄).trans
  linarith only [mul_le_mul_of_nonneg_left h₅ hpos.le,hx,hy,hz]

/-- The smaller base controls the gap independently of the larger one.
This retains the quadratic scale when one of the shifts is composite. -/
theorem bases_strict (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    {e : ℕ} (he : 0 < e) (f : ℕ) :
    2/(p:ℝ)^4 < coefficient (p^e) - coefficient (q^f) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp₁ := sub_pos.mpr hp'
  have hp₀ := zero_lt_one.trans hp'
  have hq' : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have hq₁ := sub_pos.mpr hq'
  have hq₀ := zero_lt_one.trans hq'
  have hl : (p:ℝ)+1 ≤ q := by exact_mod_cast (show p+1 ≤ q from hlt)
  have hm : (p:ℝ) ≤ q-1 := by linarith
  have hu : coefficient (q^f) - coefficient 1 ≤
      (1 + 2/(p:ℝ)) * (1/(p:ℝ)/((p:ℝ)+1)^2) := by
    apply (limit_bound hq f).trans
    calc
      _ = (1 + 2/((q:ℝ)-1)) * (1/((q:ℝ)-1)/(q:ℝ)^2) := by field_simp; ring
      _ ≤ _ := by gcongr
  have hd : 2/(p:ℝ)^4 < ((p:ℝ)+1)/((p-1:ℝ)*(p:ℝ)^3) -
      (1 + 2/(p:ℝ)) * (1/(p:ℝ)/((p:ℝ)+1)^2) := by
    field_simp
    linarith only [hp₀,sq_nonneg (p:ℝ)]
  rw [← prime_shift hp] at hd
  linarith only [hd,hu,coefficient_mono (dvd_pow_self p he.ne')]

theorem same_base (hp : p.Prime) {e f : ℕ} (hef : e < f) (hf : p^f ≤ M) :
    1/(M:ℝ)^3 ≤ coefficient (p^f) - coefficient (p^e) := by
  have hk := Nat.pow_le_pow_right hp.pos (show e+1 ≤ f from hef)
  have hle := coefficient_mono (pow_dvd_pow p (show e+1 ≤ f from hef))
  apply le_trans _ (sub_le_sub_right hle (coefficient (p^e)))
  rw [pow_succ' p e,prime_increment hp (pow_ne_zero e hp.ne_zero),Nat.factorization_pow_self hp]
  have h₁ : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h₂ := sub_pos.mpr h₁
  have h₃ : (p:ℝ)^(e+1) ≤ M := by exact_mod_cast hk.trans hf
  have hp' := hp.pos
  have ht : (p:ℝ) ≤ M := by exact_mod_cast ((Nat.le_pow (Nat.succ_pos e)).trans (hk.trans hf))
  have hm : (0:ℝ) < M := (zero_lt_one.trans h₁).trans_le ht
  have hl : (p:ℝ)^(e+1+2) ≤ (M:ℝ)^3 := by
    rw [pow_add,show (M:ℝ)^3 = (M:ℝ)*(M:ℝ)^2 by ring]
    exact mul_le_mul h₃ (pow_le_pow_left₀ (by positivity) ht _) (by positivity) (by positivity)
  rw [gain,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact mul_le_mul (by linarith) hl (by positivity) (by positivity)

private theorem base_bound (hp : p.Prime) (hq : q.Prime)
    {e f : ℕ} (he : 0 < e) (hf : 0 < f) (h₁ : p ≤ q) (h₂ : p^e ≠ q^f)
    (hM : q^f ≤ M) (hM' : p^e ≤ M) :
    2 / (M:ℝ)^4 ≤ |coefficient (p^e) - coefficient (q^f)| := by
  have hqM := (Nat.le_pow hf).trans hM
  have hM₂ : (2:ℝ) ≤ M := by exact_mod_cast (hq.two_le.trans hqM)
  have hm : 0 < (M:ℝ) := by linarith
  rcases h₁.eq_or_lt with rfl|hlt
  · have hu : 2 / (M:ℝ)^4 ≤ 1 / (M:ℝ)^3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        show (M:ℝ)^4 = M*(M:ℝ)^3 by ring]
      exact mul_le_mul_of_nonneg_right hM₂ (by positivity)
    rcases lt_or_gt_of_ne (show e ≠ f by rintro rfl; exact h₂ rfl) with h|h
    · rw [abs_sub_comm]
      exact hu.trans ((same_base hp h hM).trans (le_abs_self _))
    exact hu.trans ((same_base hp h hM').trans (le_abs_self _))
  have hn := hq.pos
  apply le_trans _ ((bases_separated hp hq hlt he f).trans (le_abs_self _))
  have hx : (p:ℝ)+1 ≤ q := by exact_mod_cast (show p+1 ≤ q from hlt)
  exact div_le_div₀ (by linarith) (by linarith) (by positivity) (by gcongr)

/-- A single bound for all prime powers, whether or not their bases agree. -/
theorem power_separation {a b M : ℕ} (ha : IsPrimePow a) (hb : IsPrimePow b)
    (haM : a ≤ M) (hbM : b ≤ M) (hne : a ≠ b) :
    2 / (M:ℝ)^4 ≤ |coefficient a - coefficient b| := by
  obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff a).mp ha
  obtain ⟨q,f,hq,hf,rfl⟩ := (isPrimePow_nat_iff b).mp hb
  rcases le_total p q with h|h
  · exact base_bound hp hq he hf h hne hbM haM
  rw [abs_sub_comm]
  exact base_bound hq hp hf he h (Ne.symm hne) haM hbM

end NumberTheory.Correlations
