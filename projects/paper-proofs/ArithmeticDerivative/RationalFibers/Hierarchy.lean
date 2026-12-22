module

public import ArithmeticDerivative.RationalFibers.Largest

/-!
# Separating whole groups of rational fibers

An active target contributes its prime main term as soon as the
denominator fits. A single height threshold identifies the group above
each fixed prime-count cutoff, uniformly over moving targets. Within the
second group all competitors have the same main term.
-/

@[expose] public section
namespace ArithmeticDerivative.RationalFibers
open NumberTheory.RationalHeight NumberTheory Finset Filter Real Topology Rankin
noncomputable section
open scoped Classical

variable {a N : ℕ} {t : ℚ}

/-- Prime-count thresholds identify all the large fibers, simultaneously
over all rational targets, including targets varying with N. -/
theorem cutoff_iff (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ,
      (primes a N).card ≤ (fiber t N).card ↔
        Active t ∧ t.den ≤ N ∧ t.num.natAbs ≤ a := by
  have hlt : 1 / ((a+1:ℕ):ℝ) < 1 / (a:ℝ) :=
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.lt_succ_self a)
  filter_upwards [uniform_remainder (by norm_num : (0:ℝ) < 1),
    (upper_limit (a+1)).eventually_lt (primes_limit a) hlt] with N hu hv t
  rw [split_count]
  constructor
  · intro hlo
    by_contra h
    have hle : ((remainder t N + if Active t ∧ t.den ≤ N then
        (primes t.num.natAbs N).card else 0 : ℕ) : ℝ) ≤ upper (a+1) N := by
      rw [Nat.cast_add,upper]
      refine add_le_add (by simpa using hu t) ?_
      split
      · rename_i hx
        have he : a+1 ≤ t.num.natAbs := by
          exact Nat.lt_of_not_ge (fun hn => h ⟨hx.1,hx.2,hn⟩)
        apply Nat.cast_le.mpr
        apply card_le_card
        intro p hp
        obtain ⟨hp,hp'⟩ := (mem_primes hx.1.numerator.1).mp hp
        exact (mem_primes (Nat.succ_pos _)).mpr ⟨hp,(Nat.mul_le_mul_right _ he).trans hp'⟩
      simp
    exact hv.not_ge (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hlo).trans hle)
      (div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)))
  rintro ⟨ht,hd,hn⟩
  rw [ite_eq_left ⟨ht,hd⟩]
  refine le_add_left (card_le_card ?_)
  intro p hp
  obtain ⟨hp,hp'⟩ := (mem_primes ha).mp hp
  exact (mem_primes ht.numerator.1).mpr ⟨hp,(Nat.mul_le_mul_right _ hn).trans hp'⟩

/-- A group of targets with a common prime main term. -/
def stratum (a N : ℕ) := (ball N).filter fun t => Active t ∧ t.num.natAbs = a

theorem mem_stratum (ha : a ≤ N) : t ∈ stratum a N ↔ Active t ∧ t.den ≤ N ∧ t.num.natAbs = a := by
  rw [stratum,mem_filter,mem_ball,height,max_le_iff]
  exact ⟨fun ⟨⟨_,hd⟩,ht,hn⟩ => ⟨ht,hd,hn⟩,fun ⟨ht,hd,hn⟩ =>
    ⟨⟨hn ▸ ha,hd⟩,ht,hn⟩⟩

theorem stratum_count (h : t ∈ stratum a N) :
    (fiber t N).card = remainder t N + (primes a N).card := by
  obtain ⟨hx,ht,hn⟩ := mem_filter.mp h
  have hd := (le_max_right _ _).trans (mem_ball.mp hx)
  rw [split_count,ite_eq_left ⟨ht,hd⟩,hn]

/-- For any fixed numerator cutoff the fibers split strictly by
numerator, with the size restriction on the denominator included. -/
theorem stratum_separation (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ stratum a N, ∀ y : ℚ,
      (Active y → y.den ≤ N → a < y.num.natAbs) → (fiber y N).card < (fiber t N).card := by
  filter_upwards [cutoff_iff ha] with N h t ht y hy
  have hl : (fiber y N).card < (primes a N).card :=
    lt_of_not_ge fun he => by
      obtain ⟨h₁,h₂,h₃⟩ := (h y).mp he
      exact (hy h₁ h₂).not_ge h₃
  rw [stratum_count ht]
  exact hl.trans_le (Nat.le_add_left _ _)

/-- Below coefficient one every nonempty group grows without bound. -/
theorem stratum_grows (ha : 1 < a) (hd : a ∣ D a) :
    Tendsto (fun N => (stratum a N).card) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  induction k with
  | zero => exact .of_forall fun _ => Nat.zero_le _
  | succ k ih =>
    obtain ⟨M,hM⟩ := eventually_atTop.1 ih
    obtain ⟨t,ht,hn,hu⟩ := constant_with_num ha hd M
    filter_upwards [eventually_ge_atTop t.den,eventually_ge_atTop a] with N hN hN'
    have hsub : stratum a M ⊂ stratum a N := by
      refine ⟨?_,fun h => ?_⟩
      · intro y hy
        obtain ⟨hx,hx'⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem_ball.mpr ((mem_ball.mp hx).trans (hu.le.trans hN)),hx'⟩
      have hm := mem_ball.mp (mem_filter.mp
        (h ((mem_stratum hN').mpr ⟨ht,hN,hn⟩))).1
      exact hu.not_ge ((le_max_right _ _).trans hm)
    exact (hM M le_rfl).trans_lt (card_lt_card hsub)

theorem stratum_limit {T : ℕ → ℚ} (h : ∀ᶠ N : ℕ in atTop, T N ∈ stratum a N) :
    Tendsto (fun N => (fiber (T N) N).card * (log N / (N:ℝ))) atTop (𝓝 (1/(a:ℝ))) := by
  have hl := (remainder_limit T 1).add (primes_limit a)
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [h] with N hN
  simp [stratum_count hN,add_mul]

theorem mem_four (hN : 4 ≤ N) :
    t ∈ stratum 4 N ↔
      t.num.natAbs = 4 ∧ ∃ p : ℕ, p.Prime ∧ t.den = p^p ∧ p^p ≤ N := by
  rw [mem_stratum hN]
  constructor
  · rintro ⟨ht,hd,hn⟩
    obtain ⟨p,hp,he⟩ := (four_iff hn).mp ht
    exact ⟨hn,p,hp,he,he ▸ hd⟩
  rintro ⟨hn,p,hp,he,hu⟩
  exact ⟨(four_iff hn).mpr ⟨p,hp,he⟩,he ▸ hu,hn⟩

/-- At fixed height, all targets in the second group precede every other
nonunit. A target with too large a denominator also falls below the group. -/
theorem second_block :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ, t ≠ 1 → t ≠ -1 →
      ((primes 4 N).card ≤ (fiber t N).card ↔ t ∈ stratum 4 N) := by
  filter_upwards [cutoff_iff (by decide : 0 < 4),eventually_ge_atTop 4] with N h hn t hp hm
  rw [h,mem_stratum hn]
  exact ⟨fun ⟨ht,hd,hu⟩ => ⟨ht,hd,hu.antisymm (ht.nonunit hp hm)⟩,
    fun ⟨ht,hd,hu⟩ => ⟨ht,hd,hu.le⟩⟩

/-- Every fixed rank after deleting ±1 has leading coefficient 1/4,
even when the chosen target varies and ties are broken arbitrarily. -/
theorem bounded_rank {T : ℕ → ℚ} (k : ℕ)
    (ht : ∀ᶠ N : ℕ in atTop, T N ≠ 1 ∧ T N ≠ -1)
    (hk : ∀ᶠ N : ℕ in atTop,
      ((otherTargets N).filter fun y => (fiber (T N) N).card < (fiber y N).card).card ≤ k) :
    (∀ᶠ N : ℕ in atTop, T N ∈ stratum 4 N) ∧
    Tendsto (fun N => (fiber (T N) N).card * (log N / (N:ℝ))) atTop (𝓝 (1/4)) := by
  suffices h : ∀ᶠ N : ℕ in atTop, T N ∈ stratum 4 N from
    ⟨h,by simpa using stratum_limit h⟩
  filter_upwards [ht,hk,second_block,
    (stratum_grows (by decide : 1 < 4) (by decide +kernel)).eventually
      (eventually_gt_atTop k)] with N hT hK hB hg
  by_contra hn
  have hl := lt_of_not_ge (mt (hB (T N) hT.1 hT.2).mp hn)
  refine hg.not_ge ((card_le_card ?_).trans hK)
  intro y hy
  obtain ⟨_,_,he⟩ := mem_filter.mp hy
  have hlt : (fiber (T N) N).card < (fiber y N).card := by
    rw [stratum_count hy]
    exact hl.trans_le (Nat.le_add_left _ _)
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlt)
  obtain ⟨h₁,h₂⟩ := mem_fiber.mp hx
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_ball.mpr h₁,h₂⟩,
    by rintro rfl; norm_num at he,by rintro rfl; norm_num at he⟩,hlt⟩

end
end ArithmeticDerivative.RationalFibers
