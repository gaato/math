module

public import ArithmeticDerivative.Pasten.HalfLoss

/-!
# Reduction to individual powers

The neighbour estimate does not need a uniformity assumption in the
exponent of the odd prime power. For a given loss tolerance, all large
exponents follow from q^j ≤ c alone.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Pasten
open Real UniqueFactorizationMonoid Finset

/-- At a fixed exponent j, the threshold for q may depend on j and ε. -/
def PowerEstimate (N : ℕ → ℕ → ℕ → Prop) (j : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ x q : ℕ,
    N x q j → Q ≤ q → (q:ℝ)^(1-ε) ≤ ↑(radical x : ℕ)

/-- Both neighbours of each fixed odd prime power satisfy the estimate. -/
def FixedPowerRadicals : Prop := ∀ j : ℕ, 2 ≤ j → PowerEstimate Neighbours j

variable {S : ℕ → ℕ → Prop}

theorem NeighbourRadicalsFor.fixed (h : NeighbourRadicalsFor (NeighboursIn S)) :
    ∀ j : ℕ, 2 ≤ j → PowerEstimate (NeighboursIn S) j := by
  intro j hj ε hε
  let η := ε/((j:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C,hC⟩ := h η hη
  obtain ⟨Q,hQ⟩ := exists_nat_gt (exp C)
  refine ⟨Q,fun x q hpair hq => ?_⟩
  have hn := hpair.1
  have hqp := hn.1.pos
  have hj' : 0 < j := by omega
  have hl := (Nat.le_pow (a := q) hj').trans (le_max_right x (q^j))
  have hc : C ≤ log ↑(max x (q^j) : ℕ) := by
    rw [← log_exp C]
    exact log_le_log (exp_pos _) (hQ.le.trans (Nat.cast_le.mpr (hq.trans hl)))
  have hu : max x (q^j) ≤ q^(j+1) := by
    have ht := hn.2.2.2
    have hlt : q^j < q^(j+1) := Nat.pow_lt_pow_right hn.1.one_lt (Nat.lt_succ_self j)
    omega
  have hv := log_le_log (by positivity : (0:ℝ) < ↑(max x (q^j) : ℕ)) (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow,log_pow,Nat.cast_add,Nat.cast_one] at hv
  have hm : η * log ↑(max x (q^j) : ℕ) ≤ ε * log q := by
    refine (mul_le_mul_of_nonneg_left hv hη.le).trans ?_
    unfold η
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have hr := Nat.radical_pos x
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (by positivity)]
  linarith only [hC x q j hpair hc,hm]

theorem uniform_of_power_estimates
    (h : ∀ j : ℕ, 2 ≤ j → PowerEstimate (NeighboursIn S) j) :
    NeighbourRadicalsFor (NeighboursIn S) := by
  intro ε hε
  let s := Icc 2 ⌈1/ε⌉₊
  choose! Q hQ using fun j (hj : j ∈ s) => h j (mem_Icc.mp hj).1 ε hε
  let B := s.sup fun j => (Q j)^j
  refine ⟨log ↑(B+1:ℕ),fun x q j hpair hc => ?_⟩
  have hn := hpair.1
  have hq := hn.1.pos
  have hr := Nat.radical_pos x
  have hj := hn.2.2.1
  have hj' : 0 < j := by omega
  have hl := log_le_log (by positivity : (0:ℝ) < ↑(q^j:ℕ))
    (Nat.cast_le.mpr (le_max_right x (q^j)))
  rw [Nat.cast_pow,log_pow] at hl
  have hlog := log_natCast_nonneg q
  by_cases hm : j ∈ s
  · have hB : B+1 ≤ max x (q^j) :=
      Nat.cast_le.mp ((log_le_log_iff (by positivity) (by positivity)).mp hc)
    have hsmall : (Q j)^j ≤ B := le_sup (f := fun i => (Q i)^i) hm
    have hle : Q j ≤ q := by
      by_contra! hlt
      have := Nat.pow_lt_pow_left hlt hj'.ne'
      have := hn.2.2.2
      omega
    have ht := log_le_log (by positivity) (hQ j hm x q hpair hle)
    rw [log_rpow (by positivity)] at ht
    have hu := log_le_log (by positivity : (0:ℝ) < q)
      (Nat.cast_le.mpr ((Nat.le_pow hj').trans (le_max_right x (q^j))))
    linarith only [ht,mul_le_mul_of_nonneg_left hu hε.le]
  have hhigh : ⌈1/ε⌉₊ < j := lt_of_not_ge (fun hle => hm (mem_Icc.mpr ⟨hj,hle⟩))
  have he : 1 ≤ (j:ℝ)*ε := (div_le_iff₀ hε).mp
    ((Nat.le_ceil (1/ε)).trans (Nat.cast_le.mpr hhigh.le))
  linarith only [log_natCast_nonneg (radical x : ℕ),mul_le_mul_of_nonneg_right he hlog,
    mul_le_mul_of_nonneg_left hl hε.le]

theorem neighbour_radicals_iff_fixed_on (S : ℕ → ℕ → Prop) :
    NeighbourRadicalsFor (NeighboursIn S) ↔ ∀ j : ℕ, 2 ≤ j → PowerEstimate (NeighboursIn S) j :=
  ⟨NeighbourRadicalsFor.fixed,uniform_of_power_estimates⟩

/-- The restriction on (c, R) must be applied on both sides. -/
theorem half_transfer_iff_fixed_on (S : ℕ → ℕ → Prop) :
    HalfTransferFor (SumsIn S) ↔ ∀ j : ℕ, 2 ≤ j → PowerEstimate (NeighboursIn S) j :=
  (half_transfer_iff_on S).trans (neighbour_radicals_iff_fixed_on S)

theorem neighbour_radicals_iff_fixed : NeighbourRadicals ↔ FixedPowerRadicals := by
  simpa only [neighboursIn_all,NeighbourRadicals,FixedPowerRadicals] using
    neighbour_radicals_iff_fixed_on (fun _ _ => True)

theorem NeighbourRadicals.fixed (h : NeighbourRadicals) : FixedPowerRadicals :=
  neighbour_radicals_iff_fixed.mp h

theorem FixedPowerRadicals.uniform (h : FixedPowerRadicals) : NeighbourRadicals :=
  neighbour_radicals_iff_fixed.mpr h

theorem half_transfer_iff_fixed : HalfTransfer ↔ FixedPowerRadicals :=
  half_transfer_iff.trans neighbour_radicals_iff_fixed

end ArithmeticDerivative.Pasten
