module

public import NumberTheory.Correlations.PrimePowers
public import NumberTheory.Correlations.Congruences

/-!
# Finite pair sums for the prime-power correlation coefficient
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations
open Finset Filter Topology Real PrimeSeries Distribution

def box (M : ℕ) := powers M ×ˢ powers M
def pairMass (z : Index × Index) := mass z.1 * mass z.2
def chance (h : ℕ) (z : Index × Index) := overlap (modulus z.1) (modulus z.2) h
def pairSum (h M : ℕ) := ∑ z ∈ box M, pairMass z * chance h z

theorem box_mono : Monotone box := fun _ _ ht =>
  Finset.product_subset_product (powers_mono ht) (powers_mono ht)

theorem pairMass_pos (z : Index × Index) : 0 < pairMass z := mul_pos (mass_pos _) (mass_pos _)

theorem pairSum_mono (h : ℕ) : Monotone (pairSum h) :=
  fun _ _ hle => sum_le_sum_of_subset_of_nonneg (box_mono hle)
    fun z _ _ => mul_nonneg (pairMass_pos z).le (overlap_nonneg _ _ _)

theorem box_bound {M : ℕ} (hm : 0 < M) :
    (∑ z ∈ box M, pairMass z) ≤ (log M * logCost)^2 := by
  unfold box pairMass
  rw [sum_product]
  simp only [← mul_sum,← sum_mul]
  rw [← sq]
  exact pow_le_pow_left₀ (sum_nonneg fun z _ => (mass_pos z).le) (mass_bound hm) _

theorem pairSum_step (h : ℕ) {M K : ℕ} (hm : 0 < M) (hk : M ≤ K) :
    pairSum h K ≤ pairSum h M + (log K * logCost)^2 / M := by
  rw [add_comm,← sub_le_iff_le_add,pairSum,pairSum,← sum_sdiff_eq_sub (box_mono hk)]
  refine le_trans (b := ∑ z ∈ box K \ box M, pairMass z * (1/(M:ℝ))) ?_ ?_
  · refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (pairMass_pos z).le
    apply overlap_le (modulus_pos _) (modulus_pos _) _ hm
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    simp only [box,mem_product,mem_powers] at hz hn
    by_contra! hc
    exact hn ⟨⟨hz.1.1,hc.1.le⟩,⟨hz.2.1,hc.2.le⟩⟩
  rw [← sum_mul,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right
    ((sum_le_sum_of_subset_of_nonneg sdiff_subset (fun z _ _ => (pairMass_pos z).le)).trans
      (box_bound (hm.trans_le hk))) (by positivity)

/-- A uniform remainder for the pair sum. -/
def tailBound (M : ℕ) : ℝ := 8 * logCost^2 * (4 + log M)^2 / M

theorem tailBound_nonneg (M : ℕ) : 0 ≤ tailBound M := by unfold tailBound; positivity

theorem tail_step {M : ℕ} (hm : 0 < M) :
    (log (2*M:ℕ) * logCost)^2 / M + tailBound (2*M) ≤ tailBound M := by
  have hm' : (0:ℝ) < M := by positivity
  have h₀ : 0 ≤ log M := log_nonneg (by exact_mod_cast hm)
  have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have ha : (log 2 + log M)^2 + 4*(4 + (log 2 + log M))^2 ≤ 8*(4+log M)^2 := by
    have ht := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have h₁ := pow_le_pow_left₀ (add_nonneg ht h₀)
      (by linarith : log 2 + log M ≤ 1 + log M) 2
    have h₃ := pow_le_pow_left₀ (by positivity : 0 ≤ 4 + (log 2 + log M))
      (by linarith : 4 + (log 2 + log M) ≤ 5 + log M) 2
    nlinarith [sq_nonneg (log M)]
  unfold tailBound
  push_cast
  rw [log_mul (by norm_num) hm'.ne']
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg logCost)]

theorem pairSum_cap (h : ℕ) {M : ℕ} (hm : 0 < M) (T : ℕ) :
    pairSum h T ≤ pairSum h M + tailBound M := by
  have step (k : ℕ) :
      pairSum h (M*2^k) + tailBound (M*2^k) ≤ pairSum h M + tailBound M := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hx : 0 < M*2^k := by positivity
      rw [pow_succ',mul_left_comm]
      exact le_trans (add_le_add_left (pairSum_step h hx (by omega : M*2^k ≤ 2*(M*2^k))) _)
        (by rw [add_assoc]; exact le_trans (add_le_add_right (tail_step hx) _) ih)
  have hl : T ≤ M*2^T :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ hm)
  exact le_trans (pairSum_mono h hl)
    ((le_add_of_nonneg_right (tailBound_nonneg _)).trans (step T))

/-- The correlation coefficient, given by increasing finite CRT sums. -/
def coefficient (h : ℕ) := ⨆ M, pairSum h M

theorem pairSum_le (h M : ℕ) : pairSum h M ≤ coefficient h :=
  le_ciSup ⟨_,Set.forall_mem_range.mpr (pairSum_cap h (show 0 < 1 by decide))⟩ M

theorem coefficient_le (h : ℕ) {M : ℕ} (hm : 0 < M) :
    coefficient h ≤ pairSum h M + tailBound M := ciSup_le (pairSum_cap h hm)

end NumberTheory.Correlations
