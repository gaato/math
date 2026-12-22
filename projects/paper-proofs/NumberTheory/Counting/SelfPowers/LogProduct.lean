module

public import NumberTheory.Counting.SelfPowers.Grid
public import NumberTheory.Counting.SelfPowers.PrimeScale
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The partition product over prime self-powers

For indices with t/log⁴ t ≤ p ≤ t, the prime number theorem compares
p log p / t with the prime's one-based index times log² t / t.
For the upper bound smaller primes have negligible total cost.
For the lower bound the product through t already gives the same limit.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.SelfPowers

open Real Filter Topology Finset Rankin PrimeSeries PrimePairs

/-- Logarithm of the product of the first n geometric factors at exponent 1/t. -/
def logProduct (t : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, loss (p i * log (p i) / t)

def mesh (t : ℝ) := (log t)^2 / t

private def start (t : ℝ) := t/(log t)^4

private theorem mesh_pos {t : ℝ} (ht : 1 < t) : 0 < mesh t :=
  div_pos (pow_pos (log_pos ht) 2) (zero_lt_one.trans ht)

private theorem mesh_zero : Tendsto mesh atTop (𝓝 0) :=
  isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero

private theorem start_top : Tendsto start atTop atTop := by
  have h : Tendsto (fun t : ℝ => log t ^ 4 / t) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero,?_⟩
    filter_upwards [eventually_gt_atTop 1] with t ht
    exact div_pos (pow_pos (log_pos ht) 4) (zero_lt_one.trans ht)
  unfold start
  simpa only [Pi.inv_def,inv_div] using h.inv_tendsto_nhdsGT_zero

private theorem start_log :
    Tendsto (fun t : ℝ => log (start t)/log t) atTop (𝓝 1) := by
  have h := ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_log_atTop).const_mul 4).const_sub 1
  rw [mul_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  have hl := log_pos ht
  have ht' := zero_lt_one.trans ht
  simp only [Function.comp_apply,id_eq,start]
  rw [log_div ht'.ne' (by positivity),log_pow]
  push_cast
  field_simp

private theorem pnt :
    Tendsto (fun t : ℝ => ((primes 1 1 t).card:ℝ) * (log t / t)) atTop (𝓝 1) := by
  have h := primeCount_limit (m := 1) (a := 1) one_pos (by decide) zero_le_one
  simp only [Nat.totient_one,Nat.cast_one,div_one] at h
  exact h.congr fun t => by simp [primeCount,PrimePairs.scale]

private theorem last_top :
    Tendsto (fun t : ℝ => mesh t * (primes 1 1 t).card) atTop atTop := by
  refine (tendsto_log_atTop.atTop_mul_pos one_pos pnt).congr ?_
  intro t
  unfold mesh
  ring

private theorem price_limit :
    Tendsto (fun i => (p i:ℝ) / (((i:ℝ)+1)*log (p i))) atTop (𝓝 1) := by
  have h := (pnt.comp p_top).inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr fun i => ?_
  have h0 : 0 ≤ (p i:ℝ) := by positivity
  have hi := (index_iff h0 i).mp le_rfl
  have hu : ¬ i+1 < (primes 1 1 (p i)).card := by
    rw [← index_iff h0,not_le]
    exact_mod_cast p_strict (Nat.lt_succ_self i)
  have he : (primes 1 1 (p i)).card = i+1 := by omega
  simp only [Function.comp_apply,he,Nat.cast_succ,← mul_div_assoc,inv_div]

private theorem price_upper {b : ℝ} (hb : 1 < b) :
    ∀ᶠ t : ℝ in atTop, ∀ i : ℕ, (p i:ℝ) ≤ t →
      p i * log (p i)/t ≤ b * mesh t * (i+1) := by
  obtain ⟨I,hI⟩ := eventually_atTop.mp (price_limit.eventually (gt_mem_nhds hb))
  have hI' : (1:ℝ) < p I := by exact_mod_cast (prime I).one_lt
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually
    (eventually_ge_atTop (p I:ℝ))] with t ht hlarge i hi
  have ht' := zero_lt_one.trans ht
  have hp : 0 < (p i:ℝ) := by exact_mod_cast (prime i).pos
  have lp := log_pos (show (1:ℝ) < p i by exact_mod_cast (prime i).one_lt)
  have hl := log_le_log hp hi
  have ht0 := log_pos ht
  unfold mesh
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff_of_pos_right ht']
  have hm : (p i:ℝ) ≤ b * ((i:ℝ)+1) * log t := by
    rcases le_or_gt I i with h|h
    · have h' := (div_lt_iff₀ (by positivity)).mp (hI i h)
      refine h'.le.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    · have h' : (p i:ℝ) ≤ p I := by exact_mod_cast (p_strict h).le
      exact h'.trans (hlarge.trans (le_mul_of_one_le_left (by positivity)
        (one_le_mul_of_one_le_of_one_le hb.le (by simp))))
  exact (mul_le_mul hm hl lp.le (by positivity)).trans_eq (by ring)

private theorem price_lower {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∀ᶠ t : ℝ in atTop, ∀ i : ℕ, start t ≤ p i →
      a * mesh t * (i+1) ≤ p i * log (p i)/t := by
  obtain ⟨c,hac,hc⟩ := exists_between ha'
  obtain ⟨I,hI⟩ := eventually_atTop.mp (price_limit.eventually (lt_mem_nhds hc))
  have h := (start_log.pow 2).const_mul c
  rw [one_pow,mul_one] at h
  filter_upwards [eventually_gt_atTop 1,start_top.eventually (eventually_gt_atTop (p I:ℝ)),
    h.eventually (lt_mem_nhds hac)] with t ht htI hval i hi
  have hl := log_pos ht
  have ht' := zero_lt_one.trans ht
  have hp : 0 < (p i:ℝ) := by exact_mod_cast (prime i).pos
  have lp := log_pos (show (1:ℝ) < p i by exact_mod_cast (prime i).one_lt)
  have hI' : (1:ℝ) < p I := by exact_mod_cast (prime I).one_lt
  have hu := hI i ((p_strict.lt_iff_lt.mp (by exact_mod_cast htI.trans_le hi)).le)
  have hu' := (lt_div_iff₀ (by positivity)).mp hu
  rw [div_pow,← mul_div_assoc,lt_div_iff₀ (by positivity)] at hval
  have hs := log_pos (hI'.trans htI)
  have hm := hval.le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hs.le (log_le_log (zero_lt_one.trans (hI'.trans htI)) hi) 2)
      (ha.trans hac).le)
  unfold mesh
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff_of_pos_right ht']
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (i:ℝ)+1)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hu'.le lp.le)

private theorem block_pos (i : ℕ) :
    0 < (p i:ℝ)*log (p i) := mul_pos (by exact_mod_cast (prime i).pos)
  (log_pos (by exact_mod_cast (prime i).one_lt))

private theorem tiny_price {t : ℝ} (ht : 2 ≤ t) (i : ℕ) :
    loss (p i * log (p i)/t) ≤ 2*log t := by
  have ht' : 0 < t := by linarith
  have hp : (2:ℝ) ≤ p i := by exact_mod_cast (prime i).two_le
  have h : 1 ≤ (p i:ℝ) * log (p i) := by
    have hlog := log_le_log (by norm_num : (0:ℝ) < 2) hp
    nlinarith [log_two_gt_d9]
  have he : 1/t ≤ exp (p i * log (p i)/t) - 1 :=
    (div_le_div_of_nonneg_right h ht'.le).trans (by linarith [add_one_le_exp (p i * log (p i)/t)])
  have hpos := (by positivity : 0 < 1/t).trans_le he
  rw [loss,log_le_iff_le_exp (by positivity),two_mul,exp_add,exp_log ht']
  have hle := one_div_le_one_div_of_le (by positivity : 0 < 1/t) he
  rw [one_div_one_div] at hle
  nlinarith

/-- An upper estimate uniform in the number of primes retained. -/
private theorem logProduct_upper {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∀ᶠ t : ℝ in atTop, ∀ n, mesh t * logProduct t n ≤ zetaTwo/a + 2/log t := by
  filter_upwards [eventually_ge_atTop 2,price_lower ha ha'] with t ht hprice n
  have ht1 : 1 < t := by linarith
  have ht0 := zero_lt_one.trans ht1
  have h0 := log_pos ht1
  have hm := mesh_pos ht1
  have hz : 0 ≤ start t := by unfold start; positivity
  let s := (range n).filter fun i => (p i:ℝ) < start t
  have hs : s ⊆ range ⌊start t⌋₊ := by
    intro i hi
    have hi' := (mem_filter.mp hi).2
    rw [mem_range]
    have h := Nat.le_floor hi'.le
    exact (show i < p i by have := Nat.add_two_le_nth_prime i; unfold p; omega).trans_le h
  have hc : (s.card:ℝ) ≤ start t := by
    have h := card_le_card hs
    rw [card_range] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le hz)
  have hu : logProduct t n ≤ (∑ i ∈ range n, loss (a*mesh t*((i:ℝ)+1))) +
      (s.card:ℝ) * (2*log t) := by
    rw [← nsmul_eq_mul,← sum_const,show s = _ from rfl, sum_filter,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : (p i:ℝ) < start t
    · rw [ite_eq_left hi]
      exact (tiny_price ht i).trans (le_add_of_nonneg_left (loss_nonneg (by positivity)))
    · rw [ite_eq_right hi,add_zero]
      exact loss_antitone (by positivity) (hprice i (not_lt.mp hi))
  refine (mul_le_mul_of_nonneg_left hu hm.le).trans ?_
  rw [mul_add]
  apply add_le_add
  · rw [le_div_iff₀' ha,← mul_assoc]
    exact grid_bound _ (by positivity)
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ 2*log t)) hm.le).trans_eq ?_
    unfold mesh start
    field_simp

private theorem logProduct_lower {b : ℝ} (hb : 1 < b) :
    ∀ᶠ t : ℝ in atTop, ∀ n ≥ (primes 1 1 t).card,
      (b*mesh t * ∑ i ∈ range (primes 1 1 t).card,
        loss (b*mesh t*((i:ℝ)+1))) / b ≤ mesh t * logProduct t n := by
  filter_upwards [eventually_gt_atTop 1,price_upper hb] with t ht hprice n hn
  have ht0 := zero_lt_one.trans ht
  rw [div_le_iff₀' (zero_lt_one.trans hb),← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (zero_lt_one.trans hb) (mesh_pos ht)).le
  unfold logProduct
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hn)
    (f := fun i => loss (p i * log (p i) / t))
    (fun i _ _ => loss_nonneg (div_pos (block_pos i) ht0)))
  exact sum_le_sum fun i hi => loss_antitone (div_pos (block_pos i) ht0)
    (hprice i ((index_iff ht0.le i).mpr (mem_range.mp hi)))

/-- Retaining at least the primes through t gives the full leading term. -/
theorem logProduct_limit {α : Type*} {l : Filter α} {t : α → ℝ} {n : α → ℕ}
    (ht : Tendsto t l atTop)
    (hn : ∀ᶠ a in l, (primes 1 1 (t a)).card ≤ n a) :
    Tendsto (fun a => mesh (t a) * logProduct (t a) (n a)) l (𝓝 zetaTwo) := by
  have hz : Tendsto (fun a : ℝ => zetaTwo/a) (𝓝 1) (𝓝 zetaTwo) := by
    simpa only [Pi.div_def,id_eq,div_one] using (tendsto_const_nhds (x := zetaTwo)).div
      (tendsto_id : Tendsto id (𝓝 (1:ℝ)) (𝓝 1)) one_ne_zero
  rw [tendsto_order]
  constructor
  · intro c hc
    have hg : ∀ᶠ b in 𝓝[>] (1:ℝ), 1 < b := self_mem_nhdsWithin
    obtain ⟨b,hb,hc'⟩ := (hg.and
      ((hz.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hc))).exists
    have hb0 := zero_lt_one.trans hb
    have hh := grid_limit (n := fun t => (primes 1 1 t).card)
      ((eventually_gt_atTop 1).mono fun t h => mul_pos hb0 (mesh_pos h))
      (by simpa using mesh_zero.const_mul b)
      (by simpa only [mul_assoc] using last_top.const_mul_atTop hb0)
    filter_upwards [ht.eventually (logProduct_lower hb),hn,
      ht.eventually ((hh.div_const b).eventually (lt_mem_nhds hc'))] with x h h' h''
    exact h''.trans_le (h _ h')
  · intro c hc
    have hg : ∀ᶠ a in 𝓝[<] (1:ℝ), a < 1 := self_mem_nhdsWithin
    have hpos : ∀ᶠ a in 𝓝[<] (1:ℝ), 0 < a :=
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
    obtain ⟨a,ha,ha0,hc'⟩ := (hg.and (hpos.and
      ((hz.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hc)))).exists
    have h := ((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_log_atTop).const_add (zetaTwo/a)
    rw [add_zero] at h
    filter_upwards [ht.eventually (logProduct_upper ha0 ha),
      ht.eventually (h.eventually (gt_mem_nhds hc'))] with x h h'
    exact (h _).trans_lt h'

end NumberTheory.Counting.SelfPowers
