module

public import ArithmeticDerivative.Pasten.FixedPowers

/-!
# A finite list of exponents for half loss

Write c = a+b and R = rad(abc). On c ≤ R^M only powers with
2 ≤ j < 2M need to be tested. For the unrestricted problem it suffices
to know an asymptotic exponent M just for consecutive integers. We can
allow an arbitrarily small increase in M even when 2M is an integer.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Pasten
open Real UniqueFactorizationMonoid

/-- The pointwise restriction c ≤ R^M. -/
def RadicalRange (M : ℝ) (c R : ℕ) : Prop := (c:ℝ) ≤ (R:ℝ)^M

/-- An asymptotic bound on the selected unit sums 1+b=c.
The threshold may depend on the exponent T > M. -/
def UnitBound (S : ℕ → ℕ → Prop) (M : ℝ) : Prop :=
  ∀ T : ℝ, M < T → ∃ C : ℕ, ∀ b : ℕ, 0 < b → C ≤ 1+b →
    S (1+b) (radical (b*(1+b))) → RadicalRange T (1+b) (radical (b*(1+b)))

variable {M : ℝ} {S : ℕ → ℕ → Prop}

/-- For j ≥ 2M, choose T so that (2-ε)T ≤ j. Then
q^((2-ε)T) ≤ q^j ≤ c ≤ (q rad(x))^T. -/
theorem UnitBound.power_estimate (h : UnitBound S M) (hM : 0 < M)
    {j : ℕ} (hj : 2*M ≤ (j:ℝ)) : PowerEstimate (NeighboursIn S) j := by
  intro ε hε
  let T := M * (1+ε/2)
  have hT : M < T := lt_mul_of_one_lt_right hM (by linarith)
  have hle : (2-ε)*T ≤ (j:ℝ) := by
    apply le_trans _ hj
    unfold T
    linarith only [mul_nonneg hM.le (sq_nonneg ε)]
  obtain ⟨C,hC⟩ := h T hT
  refine ⟨C,fun x q hpair hq => ?_⟩
  obtain ⟨hn,hS⟩ := hpair
  obtain ⟨b,hb,_,t,he⟩ := hn.layout
  have hj' : 0 < j := lt_of_lt_of_le (by decide : 0 < 2) hn.2.2.1
  have hp : q^j ≤ 1+b := (le_max_right x _).trans_eq he
  have hr := t.prime_radical hn.1 hj'
  rw [one_mul] at hr
  rw [he,← hr] at hS
  have hu := hC b hb (hq.trans ((Nat.le_pow hj').trans hp)) hS
  unfold RadicalRange at hu
  rw [hr,Nat.cast_mul] at hu
  have hq' : (0:ℝ) < q := by exact_mod_cast hn.1.pos
  have hv : (q:ℝ)^(2-ε) ≤ (↑(radical x : ℕ):ℝ) * q := by
    apply (rpow_le_rpow_iff (by positivity) (by positivity) (hM.trans hT)).mp
    rw [← rpow_mul hq'.le]
    refine (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.1.one_lt.le) hle).trans ?_
    rw [rpow_natCast]
    exact le_trans (by exact_mod_cast hp) hu
  rw [show (2:ℝ)-ε = 1-ε+1 by ring,rpow_add_one hq'.ne'] at hv
  exact (mul_le_mul_iff_left₀ hq').mp hv

/-- The cutoff is strict. The test at j = 2M follows from the unit bound. -/
theorem UnitBound.half_iff (h : UnitBound S M) (hM : 0 < M) :
    HalfTransferFor (SumsIn S) ↔
      ∀ j : ℕ, 2 ≤ j → (j:ℝ) < 2*M → PowerEstimate (NeighboursIn S) j := by
  rw [half_transfer_iff_fixed_on]
  refine ⟨fun hh j hj _ => hh j hj,fun hh j hj => ?_⟩
  rcases lt_or_ge (j:ℝ) (2*M) with hlt|hle
  · exact hh j hj hlt
  · exact h.power_estimate hM hle

theorem radicalRange_unitBound (M : ℝ) : UnitBound (RadicalRange M) M := by
  intro T hT
  refine ⟨0,fun b _ _ hr => hr.trans ?_⟩
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.radical_pos (b*(1+b))) hT.le

/-- No global abc assumption. Both sides are restricted to c ≤ R^M. -/
theorem half_transfer_iff_in_range (hM : 0 < M) :
    HalfTransferFor (SumsIn (RadicalRange M)) ↔
      ∀ j : ℕ, 2 ≤ j → (j:ℝ) < 2*M → PowerEstimate (NeighboursIn (RadicalRange M)) j :=
  (radicalRange_unitBound M).half_iff hM

/-- The same finite criterion on all triples, given only an asymptotic
radical bound for consecutive integers. -/
theorem half_transfer_iff_of_unit_bound (hM : 0 < M) (h : UnitBound (fun _ _ => True) M) :
    HalfTransfer ↔ ∀ j : ℕ, 2 ≤ j → (j:ℝ) < 2*M → PowerEstimate Neighbours j := by
  simpa only [sumsIn_all,neighboursIn_all,HalfTransfer] using h.half_iff hM

/-- At M = 3/2 the only exponent below the cutoff is 2. -/
theorem UnitBound.half_iff_squares (h : UnitBound S (3/2)) :
    HalfTransferFor (SumsIn S) ↔ PowerEstimate (NeighboursIn S) 2 := by
  rw [h.half_iff (by norm_num)]
  refine ⟨fun hh => hh 2 le_rfl (by norm_num),fun hh j hj hlt => ?_⟩
  have hu : (j:ℝ) < 3 := hlt.trans_le (by norm_num)
  have : j < 3 := by exact_mod_cast hu
  rwa [show j = 2 by omega]

/-- On R ≥ c^(2/3), only the neighbours of odd prime squares in
that same range need checking. -/
theorem half_transfer_iff_squares_in_range :
    HalfTransferFor (SumsIn (RadicalRange (3/2))) ↔
      PowerEstimate (NeighboursIn (RadicalRange (3/2))) 2 :=
  (radicalRange_unitBound _).half_iff_squares

end ArithmeticDerivative.Pasten
