module

public import NumberTheory.Counting.SelfPowers.Products
public import NumberTheory.Counting.SelfPowers.Simplex
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparison with two sorted simplices

Shift every prime index by a in the lower bound, to avoid every prime
divisor of a. Allow all primes for the upper bound. The sums of prime
indices and log self-powers agree up to o(1) in their respective units,
uniformly over all k-tuples on either side.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.SelfPowers

open Real Filter Topology Finset

variable {N a k b : ℕ} {x y ε : ℝ} {xs : List ℕ}

private theorem compare_sum {f g : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hl : xs.length = k)
    (hg : ∀ i, f i ≤ 1 → g i ≤ f i + ε)
    (hx : x ≤ 1) (hs : (xs.map f).sum ≤ x) :
    (xs.map g).sum ≤ x + k*ε := by
  have hh (i : ℕ) (hi : i ∈ xs) : g i ≤ f i + ε := by
    apply hg
    refine (List.single_le_sum ?_ _ (List.mem_map_of_mem hi)).trans (hs.trans hx)
    simpa only [List.forall_mem_map] using (fun j _ => hf j : ∀ j ∈ xs, 0 ≤ f j)
  have h := List.sum_le_sum hh
  have he : (xs.map fun i => f i + ε).sum = (xs.map f).sum + k * ε := by
    rw [List.sum_map_add (g := fun _ => ε)]
    simp [hl]
  rw [he] at h
  exact h.trans (by gcongr)

private theorem indices_sum (xs : List ℕ) (s : ℝ) :
    (xs.map fun i : ℕ => (i:ℝ)/s).sum = (xs.sum:ℝ)/s := by
  induction xs with
  | nil => simp
  | cons i xs ih => rw [List.map_cons,List.sum_cons,ih,List.sum_cons,Nat.cast_add,add_div]

private theorem product_bound (hN : 1 < (N:ℝ)) :
    product b xs ≤ N ↔ (xs.map fun i => cost N (i+b)).sum ≤ 1 := by
  have hn := zero_lt_one.trans hN
  rw [product_cost,div_le_iff₀ (log_pos hN),one_mul,log_le_log_iff
    (Nat.cast_pos.mpr (product_pos ..)) hn,Nat.cast_le]

theorem products_lower (ha : 0 < a) (k : ℕ) (hx' : 0 ≤ x) (hx : x < 1) :
    ∀ᶠ N : ℕ in atTop, (parts k ⌊x*size N⌋₊).card ≤ (products a k N).card := by
  let ε := (1-x)/(k+1:ℝ)
  have he : 0 < ε := div_pos (by linarith) (by positivity)
  have hb : x + k*ε ≤ 1 := by
    have h : (k+1:ℝ)*ε = 1-x := mul_div_cancel₀ _ (by positivity)
    linarith
  filter_upwards [cost_index a he,size_top.eventually (eventually_gt_atTop 0),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with N h hs hN
  apply card_le_card_of_injOn (product a)
  · intro xs hh
    obtain ⟨hl,_,hi⟩ := mem_parts.mp hh
    have hu : (xs.map fun i : ℕ => (i:ℝ)/size N).sum ≤ x := by
      rw [indices_sum,div_le_iff₀ hs]
      exact (Nat.le_floor_iff (mul_nonneg hx' hs.le)).mp hi
    have hv := compare_sum (fun i => div_nonneg (Nat.cast_nonneg i) hs.le)
      hl (fun i => (h i).1) hx.le hu
    exact mem_products.mpr ⟨(product_bound hN).mpr (hv.trans hb),
      avoids ha xs,hl ▸ product_factors a xs⟩
  intro xs hxs ys hys heq
  exact product_inj (mem_parts.mp hxs).2.1 (mem_parts.mp hys).2.1 heq

theorem products_upper (a k : ℕ) (hy : 1 < y) :
    ∀ᶠ N : ℕ in atTop, (products a k N).card ≤ (parts k ⌊y*size N⌋₊).card := by
  let ε := (y-1)/(k+1:ℝ)
  have he : 0 < ε := div_pos (by linarith) (by positivity)
  have hb : 1 + k*ε ≤ y := by
    have h : (k+1:ℝ)*ε = y-1 := mul_div_cancel₀ _ (by positivity)
    linarith
  filter_upwards [cost_index 0 he,size_top.eventually (eventually_gt_atTop 0),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with N h hs hN
  refine le_trans (card_le_card (show products a k N ⊆
    (parts k ⌊y*size N⌋₊).image (product 0) from ?_)) card_image_le
  intro d hd
  obtain ⟨hl,_,hf⟩ := mem_products.mp hd
  obtain ⟨xs,hx,hs',rfl⟩ := sorted_product hf
  have hv := compare_sum (fun i => cost_nonneg N (i+0)) hx (fun i => (h i).2) le_rfl
    ((product_bound hN).mp hl)
  rw [indices_sum] at hv
  exact mem_image.mpr ⟨xs,mem_parts.mpr ⟨hx,hs',Nat.le_floor
    ((div_le_iff₀ hs).mp (hv.trans hb))⟩,rfl⟩


/-- Count distinct products of exactly k prime self-powers, with
repetitions allowed, coprime to a fixed positive integer. -/
theorem products_limit (ha : 0 < a) (k : ℕ) :
    Tendsto (fun N => ((products a k N).card:ℝ) / size N ^ k) atTop
      (𝓝 (1 / (k.factorial:ℝ)^2)) := by
  have hc : ContinuousAt (fun x : ℝ => x^k / (k.factorial:ℝ)^2) 1 :=
    (continuousAt_id.pow k).div_const _
  have hl : Tendsto (fun x : ℝ => x^k / (k.factorial:ℝ)^2) (𝓝[<] 1)
      (𝓝 (1 / (k.factorial:ℝ)^2)) := by
    simpa only [one_pow] using hc.continuousWithinAt (s := Set.Iio 1) |>.tendsto
  have hr : Tendsto (fun x : ℝ => x^k / (k.factorial:ℝ)^2) (𝓝[>] 1)
      (𝓝 (1 / (k.factorial:ℝ)^2)) := by
    simpa only [one_pow] using hc.continuousWithinAt (s := Set.Ioi 1) |>.tendsto
  have hlo : ∀ᶠ x : ℝ in 𝓝[<] 1, x < 1 := self_mem_nhdsWithin
  have hhi : ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro c h
    obtain ⟨x,hc',hx,hx'⟩ := ((hl.eventually (lt_mem_nhds h)).and
      (hlo.and
        (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)))).exists
    filter_upwards [(parts_dilate size_top k hx').eventually (lt_mem_nhds hc'),
      products_lower ha k hx'.le hx,size_top.eventually (eventually_gt_atTop 0)]
      with N hn hN hs
    exact lt_of_lt_of_le hn (div_le_div_of_nonneg_right (Nat.cast_le.mpr hN) (by positivity))
  intro c h
  obtain ⟨y,hc',hy⟩ := ((hr.eventually (gt_mem_nhds h)).and
    hhi).exists
  filter_upwards [(parts_dilate size_top k (zero_lt_one.trans hy)).eventually (gt_mem_nhds hc'),
    products_upper a k hy,size_top.eventually (eventually_gt_atTop 0)] with N hn hN hs
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hN) (by positivity)) hn

end NumberTheory.Counting.SelfPowers
