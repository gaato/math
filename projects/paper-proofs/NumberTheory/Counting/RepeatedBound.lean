module

public import NumberTheory.Counting.RepeatedPrime
public import NumberTheory.Counting.RankinScale
import NumberTheory.Counting.PrimeWeight
import NumberTheory.Counting.Squarefree

/-!
# A Rankin upper bound for the Ivić–Pomerance count

In the slice with largest prime p, use a Rankin exponent depending on p.
Keep a factor 1/p before summing the slices. A logarithmic weight on
large primes in the Euler product saves enough to retain the second term
in the exponent, without assuming any smooth-number asymptotic.
-/

@[expose] public section
namespace NumberTheory.Rankin
noncomputable section
open Finset Real Filter Topology

variable {p N : ℕ} {a c : ℝ}

private def mass (N : ℕ) := ∑ p ∈ primesBelow N, (p:ℝ)⁻¹

private theorem mass_le (hn : 1 < N) (hl : log 10 ≤ log (log N)) (hu : 1 ≤ log N) :
    mass N ≤ 4 * log (log N) := by
  have hb := Counting.squarefree_product_le (Subset.refl (primesBelow N)) hn
  have he : (∏ p ∈ primesBelow N, ((p:ℝ)⁻¹+1)) ≤ 10 * log N := hb.trans (by linarith)
  have h := log_le_log (by exact prod_pos (fun _ _ => by positivity)) he
  rw [log_prod (fun _ _ => by positivity),log_mul (by norm_num) (by linarith : log N ≠ 0)] at h
  refine le_trans (b := 2 * ∑ p ∈ primesBelow N, log ((p:ℝ)⁻¹+1)) ?_ (by linarith)
  rw [mass,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast (mem_primesBelow.mp hp).2.two_le
  have hb' := one_sub_inv_le_log_of_pos (by positivity : 0 < (p:ℝ)⁻¹ + 1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 2))
  have hp₀ : 0 < (p:ℝ) := by linarith
  field_simp
  linarith

private theorem product_bound (hp : p ∈ primesBelow N) (ha : 0 < a)
    {r : ℝ} (hr : 2*a ≤ r) (hl : log p ≤ r) :
    ∑ q ∈ primesBelow (p+1), loss (log q * (1-a/r)) ≤
      4*exp (a/2)*mass N + 32*exp a/a := by
  obtain ⟨hpN,hp⟩ := mem_primesBelow.mp hp
  have hr₀ : 0 < r := by linarith
  have ht : 0 < a/r := by positivity
  have ht₁ : a/r < 1 := (div_lt_one hr₀).mpr (by linarith)
  have hpow : (p:ℝ)^(a/r) ≤ exp a := by
    have := hp.pos
    rw [rpow_def_of_pos (by positivity),exp_le_exp]
    exact (mul_le_mul_of_nonneg_right hl ht.le).trans_eq (by field_simp)
  have hsum := prime_weight_pos hp.pos ht ht₁
  have hsub : primesBelow (p+1) ⊆ primesBelow N := by
    intro q hq
    obtain ⟨hq,h⟩ := mem_primesBelow.mp hq
    exact mem_primesBelow.mpr ⟨by omega,h⟩
  have hmass : (∑ q ∈ primesBelow (p+1), (q:ℝ)⁻¹) ≤ mass N :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hlarge : 8/r * (∑ q ∈ primesBelow (p+1), log q * (q:ℝ)^(a/r-1)) ≤ 32*exp a/a := by
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 8/r)).trans ?_
    field_simp
    linarith [exp_pos a]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hmass
    (by positivity : 0 ≤ 4*exp (a/2))) hlarge)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hqp := (mem_primesBelow.mp hq).2
  have hq₀ := hqp.pos
  by_cases hsmall : log q ≤ r/2
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity)
      (mul_nonneg (log_natCast_nonneg _) (by positivity)))
    have he : (q:ℝ) ≤ exp (1/2*r) :=
      (log_le_iff_le_exp (by positivity)).mp (by linarith)
    have h := loss_smooth hqp hr₀ ha hr he
    rwa [show 1/2*a = a/2 by ring,div_eq_mul_inv _ (q:ℝ)] at h
  apply le_add_of_nonneg_of_le (by positivity)
  have he : (q:ℝ) ≤ exp (log q / r * r) := by
    rw [div_mul_cancel₀ _ hr₀.ne',exp_log (by positivity)]
  refine (loss_smooth hqp hr₀ ha hr he).trans ?_
  rw [rpow_def_of_pos (by positivity),mul_sub,mul_one,exp_sub,exp_log (by positivity),
    show log q / r * a = log q * (a/r) by ring]
  field_simp
  linarith

-- A = log W and r = log p + 2A. The extra 2A keeps the
-- exponent at least 1/2 even when p is small.
private theorem slice_exponent {s L : ℝ} (hs : 0 ≤ s) (ha : 0 < a)
    (he : c^2 = 4*a*L) :
    (L-2*s) * (1-a/(s+2*a)) ≤ L-s-c+4*a := by
  have hr : 0 < s+2*a := by positivity
  have h : c*(s+2*a) ≤ (s+2*a)^2 + a*L := by
    nlinarith only [he,sq_nonneg (2*(s+2*a)-c)]
  field_simp
  nlinarith only [h,sq_nonneg a]

private theorem slice_bound (hn : 1 < N) (hp : p ∈ primesBelow N) (ha : 0 < a)
    (he : c^2 = 4*a*log N) :
    ((smooth (p+1) (N/p^2)).card:ℝ) ≤
      (p:ℝ)⁻¹ * (N * exp (-c + 4*a + 4*exp (a/2)*mass N + 32*exp a/a)) := by
  have hprod := product_bound hp ha (r := log p + 2*a)
  obtain ⟨hpN,hp⟩ := mem_primesBelow.mp hp
  have hp₀ := hp.pos
  have hn₀ : 0 < N := by omega
  by_cases hz : N/p^2 = 0
  · have hempty : smooth (p+1) (N/p^2) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun n h =>
        (mem_smooth.mp h).1.not_ge ((mem_smooth.mp h).2.1.trans hz.le)
    rw [hempty,card_empty,Nat.cast_zero]
    positivity
  have hx := Nat.pos_of_ne_zero hz
  let r := log p + 2*a
  have hr : 2*a ≤ r := le_add_of_nonneg_left (log_natCast_nonneg _)
  have hr₀ : 0 < r := by linarith
  have hd : 0 < 1-a/r := sub_pos.mpr ((div_lt_one hr₀).mpr (by linarith))
  have hm : Removes (fun _ => True) (fun _ => 1) := fun p _ =>
    ⟨Nat.one_pos,fun _ _ h => ⟨by simpa using h,trivial⟩⟩
  have hs : PrimeSet (primesBelow (p+1)) := fun _ h => (mem_primesBelow.mp h).2
  have hsum := hprod hr (le_add_of_nonneg_right (by positivity))
  have hlog : log ↑(N/p^2 : ℕ) ≤ log N - 2 * log p := by
    have hle : (↑(N/p^2 : ℕ):ℝ) ≤ N / (p:ℝ)^2 := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self N (p^2)
    have h := log_le_log (by positivity) hle
    rwa [log_div (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at h
  refine (card_bound hm hs hd hx (Subset.refl _)).trans ?_
  simp only [Nat.cast_one,one_mul]
  rw [show (p:ℝ)⁻¹ = exp (-log p) by rw [exp_neg,exp_log (by positivity)],← exp_log (by positivity : 0 < (N:ℝ)),
    ← exp_add,← exp_add,exp_le_exp]
  have h := (mul_le_mul_of_nonneg_right hlog hd.le).trans (slice_exponent (log_natCast_nonneg p) ha he)
  linarith only [h,hsum]

theorem repeated_bound :
    ∀ᶠ N : ℕ in atTop, ((repeated N).card:ℝ) ≤ N * exp (-saving N + 34*lossScale N) := by
  filter_upwards [eventually_gt_atTop 1,loglog_top.eventually (eventually_ge_atTop 10),
    lossScale_budget] with N hn hy hb
  let a := log (ivicScale N)
  have hy₀ : 10 ≤ log (log N) := hy
  have hya : log (log N) ≤ 2*a := (scale_bounds hn (by linarith)).1
  have ha : 0 < a := by linarith
  have hl : 1 ≤ log N := by
    have hL := log_pos (show (1:ℝ) < N by exact_mod_cast hn)
    linarith [log_le_sub_one_of_pos hL]
  have he : saving N ^ 2 = 4*a*log N := by
    rw [saving,mul_pow,sq_sqrt (mul_nonneg ha.le (log_natCast_nonneg _))]
    unfold a
    ring
  have h := Nat.cast_le (α := ℝ) |>.mpr (repeated_card_le N)
  rw [Nat.cast_sum] at h
  refine h.trans ((sum_le_sum fun p hp => slice_bound hn hp ha he).trans ?_)
  rw [← sum_mul]
  have hm : mass N ≤ exp (mass N) := by linarith [add_one_le_exp (mass N)]
  refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
  rw [mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  have hu : mass N ≤ 8*a := (mass_le hn
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]) hl).trans (by linarith)
  have hc : 1 ≤ exp (a/2) := one_le_exp_iff.mpr (by linarith)
  have hw : 0 < ivicScale N := by
    unfold ivicScale
    exact sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  have hd : exp a / a = lossScale N := by unfold a lossScale; rw [exp_log hw]
  change 32*a*exp (a/2) ≤ lossScale N at hb
  rw [show 32*exp a/a = 32*lossScale N by rw [← hd]; ring]
  linarith only [hu,mul_le_mul_of_nonneg_left hu (exp_pos (a/2)).le,
    mul_le_mul_of_nonneg_right hc ha.le,hb,ha.le]

end
end NumberTheory.Rankin
