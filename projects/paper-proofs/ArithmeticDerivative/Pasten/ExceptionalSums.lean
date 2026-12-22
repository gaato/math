module

public import ArithmeticDerivative.Pasten.Criterion
public import NumberTheory.Counting.PowerNeighbours.Series
public import NumberTheory.Counting.Radicals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A power saving in the number of possible exceptions
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Pasten
open Finset Generalized UniqueFactorizationMonoid
open scoped Classical
open Real Filter NumberTheory.Counting.Radicals

variable {c : ℕ} {ε η s : ℝ}

/-- A sum c is counted once if at least one admissible triple and
one nonnegative radical loss violate the half-loss estimate. -/
def Obstruction (ε : ℝ) (c : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ Nonexceptional a b ∧ a+b = c ∧
    ∃ δ : ℝ, 0 ≤ δ ∧ (1-δ)*log c ≤ log ↑(radical (a*b*c) : ℕ) ∧
    ¬ ∃ e : ℕ, energy a b = ↑e ∧ Small a b e ∧
      (e:ℝ) < (c:ℝ) ^ (1/2+δ/2+ε)

/-- A failed estimate singles out a neighbouring pair before one
chooses how to count the exceptions. -/
theorem Obstruction.pair (h : Obstruction ε c) (hη : 0 < η) (he : η < 2*ε)
    (hc : threshold (min (min ((2*ε-η)/4) (1/2)) η) ≤ log c) :
    ∃ x q j : ℕ, Neighbours x q j ∧ 0 < x ∧ max x (q^j) = c ∧
      log ↑(radical x : ℕ) + η * log c < log q := by
  obtain ⟨a,b,ha,hb,hab,h,rfl,δ,hδ,hr,hfail⟩ := h
  obtain ⟨x,q,j,hn,t,hl,_⟩ := (half_or_exact ha hb hab h hδ hη he hc hr).resolve_left hfail
  exact ⟨x,q,j,hn,t.posX,t.neighbours.2.1,hl⟩

theorem Obstruction.small_pair (h : Obstruction ε c) (hη : 0 < η) (he : η < 2*ε)
    (hc : threshold (min (min ((2*ε-η)/4) (1/2)) η) ≤ log c) :
    ∃ x q j : ℕ, Neighbours x q j ∧ 0 < x ∧ max x (q^j) = c ∧
      (↑(radical x : ℕ):ℝ) < (c:ℝ) ^ (1/2-η) := by
  obtain ⟨x,q,j,hn,hx,hm,hl⟩ := h.pair hη he hc
  refine ⟨x,q,j,hn,hx,hm,?_⟩
  have hp' : 0 < c := by omega
  have hq := hn.1.pos
  have hsq : q^2 ≤ c := (Nat.pow_le_pow_right hq hn.2.2.1).trans (by omega)
  have hh := log_le_log (by positivity : (0:ℝ) < ↑(q^2 : ℕ)) (Nat.cast_le.mpr hsq)
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at hh
  have hp := Nat.radical_pos x
  rw [← log_lt_log_iff (by positivity) (by positivity),log_rpow (by positivity)]
  linarith only [hh,hl]

theorem Obstruction.small_radical (h : Obstruction ε c) (hη : 0 < η) (he : η < 2*ε)
    (hc : threshold (min (min ((2*ε-η)/4) (1/2)) η) ≤ log c) :
    ∃ x : ℕ, 0 < x ∧ (x = c ∨ x+1 = c) ∧
      (↑(radical x : ℕ):ℝ) < (c:ℝ) ^ (1/2-η) := by
  obtain ⟨x,q,j,hn,hx,hm,hr⟩ := h.small_pair hη he hc
  have had := hn.2.2.2
  exact ⟨x,hx,by omega,hr⟩

/-- Above a quarter of tolerance there are no large exceptions. -/
theorem eventually_no_obstruction (hε : 1/4 < ε) : ∀ᶠ c in atTop, ¬ Obstruction ε c := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop
    (threshold (min (min ((2*ε-1/2)/4) (1/2)) (1/2))))] with c hc h
  obtain ⟨x,_,_,hx⟩ := h.small_radical (by norm_num : (0:ℝ) < 1/2) (by linarith) hc
  rw [sub_self,rpow_zero] at hx
  exact hx.not_ge (by exact_mod_cast (show 1 ≤ radical x from Nat.radical_pos x))

def obstructionWeight (ε s : ℝ) (c : ℕ) :=
  if Obstruction ε c then (c:ℝ)^(-s) else 0

/-- Even allowing the choice of δ to vary, the exceptional sums have
convergent s-series at every exponent s > 1/2 - 2ε. -/
theorem obstruction_summable_of_radical (hε : 0 < ε) (hs : 1/2-2*ε < s) :
    Summable (obstructionWeight ε s) := by
  obtain ⟨η,hη,he⟩ := exists_between
    (show max 0 (1/2-s) < 2*ε from max_lt (by linarith) (by linarith))
  obtain ⟨hη,hs'⟩ := max_lt_iff.mp hη
  let σ := s-(1/2-η)
  have hσ : 0 < σ := by unfold σ; linarith
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hm := NumberTheory.Counting.Radicals.summable hσ
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_norm_bounded_eventually_nat (hm.add ((summable_nat_add_iff 1).mpr hm))
  have hth := (ht.comp (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop
    (threshold (min (min ((2*ε-η)/4) (1/2)) η)))
  filter_upwards [hth] with n hn
  rw [obstructionWeight]
  split
  next hf =>
    obtain ⟨x,hx,he',hr⟩ := hf.small_radical hη he hn
    have hp : (0:ℝ) < ↑(n+1 : ℕ) := by positivity
    have hx' : x ≤ n+1 := by omega
    have hd := Nat.radical_pos x
    rw [Real.norm_of_nonneg (by positivity),rpow_neg hp.le]
    apply le_trans (b := weight σ x)
    · rw [weight,one_div]
      apply inv_anti₀ (by positivity)
      calc
        _ ≤ (↑(n+1 : ℕ):ℝ)^(1/2-η) * (↑(n+1 : ℕ):ℝ)^σ :=
          mul_le_mul hr.le (rpow_le_rpow (by positivity) (Nat.cast_le.mpr hx') hσ.le)
            (by positivity) (by positivity)
        _ = _ := by rw [← rpow_add hp,show 1/2-η+σ = s by unfold σ; ring]
    rcases he' with rfl|he'
    · exact le_add_of_nonneg_left (nonneg _ _)
    rw [show x = n by omega]
    exact le_add_of_nonneg_right (nonneg _ _)
  next =>
    rw [norm_zero]
    exact add_nonneg (nonneg _ _) (nonneg _ _)

/-- The fourth-root exponent is independent of the fixed tolerance. -/
theorem obstruction_summable_of_power (hε : 0 < ε) (hs : 1/4 < s) :
    Summable (obstructionWeight ε s) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Summable.of_norm_bounded_eventually_nat
    (NumberTheory.Counting.PowerNeighbours.summable hs)
  filter_upwards [ht.eventually (eventually_ge_atTop
    (threshold (min (min ((2*ε-ε)/4) (1/2)) ε)))] with c hc
  rw [obstructionWeight]
  split
  next hf =>
    obtain ⟨x,q,j,hn,hx,hm,hl⟩ := hf.pair hε (by linarith) hc
    have hr := Nat.radical_pos x
    have hq := hn.1.pos
    have hd : radical x < q := by
      apply Nat.cast_lt (α := ℝ) |>.mp
      rw [← log_lt_log_iff (by positivity) (by positivity)]
      exact (le_add_of_nonneg_right (mul_nonneg hε.le (log_natCast_nonneg c))).trans_lt hl
    have he : NumberTheory.Counting.PowerNeighbours.Candidate c :=
      ⟨q,j,x,hn.1.one_lt,hn.2.2.1,hx,hd,hn.2.2.2.symm,hm⟩
    rw [ite_eq_left he,Real.norm_of_nonneg (by positivity)]
  rw [norm_zero]
  split <;> positivity

/-- Use the sharper of the radical and perfect-power counts. -/
theorem obstruction_summable (hε : 0 < ε) (hs : min (1/4) (1/2-2*ε) < s) :
    Summable (obstructionWeight ε s) :=
  (min_lt_iff.mp hs).elim (obstruction_summable_of_power hε)
    (obstruction_summable_of_radical hε)

def exceptionalSums (ε : ℝ) (X : ℕ) : Finset ℕ := (Icc 1 X).filter (Obstruction ε)

theorem obstruction_count_of_summable (ht : Summable (obstructionWeight ε s)) (hs' : 0 ≤ s) :
    ∃ C : ℝ, ∀ X : ℕ, ((exceptionalSums ε X).card:ℝ) ≤ C * (X:ℝ)^s := by
  have hp (n : ℕ) : 0 ≤ obstructionWeight ε s n := by
    rw [obstructionWeight]
    split <;> positivity
  refine ⟨∑' n, obstructionWeight ε s n,fun X => ?_⟩
  let S := exceptionalSums ε X
  apply le_trans _ (mul_le_mul_of_nonneg_right (ht.sum_le_tsum S (fun n _ => hp n))
    (by positivity : 0 ≤ (X:ℝ)^s))
  rw [sum_mul,show (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) by simp]
  apply sum_le_sum
  intro c hc
  obtain ⟨hm,hf⟩ := mem_filter.mp hc
  obtain ⟨hc,hx⟩ := mem_Icc.mp hm
  have hc' : 0 < c := hc
  rw [obstructionWeight,ite_eq_left hf,rpow_neg (by positivity),le_inv_mul_iff₀ (by positivity),mul_one]
  exact rpow_le_rpow (by positivity) (Nat.cast_le.mpr hx) hs'

/-- Count by c, over all a,b and all admissible δ simultaneously. -/
theorem obstruction_count (hε : 0 < ε) (hs : min (1/4) (1/2-2*ε) < s) (hs' : 0 ≤ s) :
    ∃ C : ℝ, ∀ X : ℕ, ((exceptionalSums ε X).card:ℝ) ≤ C * (X:ℝ)^s :=
  obstruction_count_of_summable (obstruction_summable hε hs) hs'

end ArithmeticDerivative.Pasten
