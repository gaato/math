module

public import ArithmeticDerivative.Affine.Homogeneous
public import NumberTheory.Counting.RepeatedBound
public import NumberTheory.Counting.SelfPowers.Rankin
public import ArithmeticDerivative.RationalFibers.Height

/-!
# Uniform bounds for rational fibers outside prime multiples
-/

@[expose] public section
namespace ArithmeticDerivative.RationalFibers

open NumberTheory.RationalHeight
open NumberTheory

noncomputable section
open Finset Real Filter Topology Rankin
open scoped Classical

variable {t : ℚ} {N d : ℕ} {B : ℝ} {S : Finset ℚ}

theorem denominator_card (hS : ∀ x ∈ S, 0 < x ∧ height x ≤ N ∧ Dq x = t) :
    (S.image Rat.den).card ≤ Counting.count (fun n => n ∣ D n) N := by
  have get (d) (hd : d ∈ S.image Rat.den) :
      ∃ n : ℕ, 0 < d ∧ d ≤ N ∧ n.Coprime d ∧ Dq ((n:ℚ)/d) = t := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨hl,hu,ht⟩ := hS x hx
    exact ⟨x.num.natAbs,x.den_pos,(height_iff.mp hu).2,x.reduced,by rwa [UnitPreimages.repr hl]⟩
  refine card_le_card_of_injOn core ?_ ?_
  · intro d hd
    obtain ⟨_,hl,hu,_⟩ := get d hd
    simp only [mem_coe,mem_filter,mem_Ioc]
    exact ⟨⟨Nat.pos_of_dvd_of_pos (core_dvd hl) hl,(Nat.le_of_dvd hl (core_dvd hl)).trans hu⟩,
      core_integral d⟩
  intro d hd e he h
  obtain ⟨n,hd,_,hn,hd'⟩ := get d hd
  obtain ⟨m,he,_,hm,he'⟩ := get e he
  exact core_injective hd he hn hm (hd'.trans he'.symm) h

theorem numerator_unique (t : ℚ) (hd : 0 < d) (K : ℝ) :
    UniqueAbove (fun n => n.Coprime d ∧ Extra t ((n:ℚ)/d)) K := by
  intro m p q hm hp hq _ _ h g
  let c := (m:ℚ)/d
  have hc : 0 < c := by unfold c; positivity
  have h₁ : (↑(m*p):ℚ)/d = c*p := by unfold c; push_cast; ring
  have h₂ : (↑(m*q):ℚ)/d = c*q := by unfold c; push_cast; ring
  obtain ⟨hcop,h⟩ := h
  obtain ⟨_,g⟩ := g
  rw [h₁] at h
  rw [h₂] at g
  have he : Dq c*p + c = t := (mul_prime c hp).symm.trans h.1
  have hv : Dq c*q + c = t := (mul_prime c hq).symm.trans g.1
  have hne : Dq c ≠ 0 := by
    intro hdc
    rw [hdc,zero_mul,zero_add] at he
    apply h.2
    refine ⟨⟨he ▸ hc.ne',p,hp,by rw [he]⟩,?_⟩
    rw [← he,← h₁,reduced_den hd hcop]
    exact (reduced_den hd (hcop.of_dvd_left (dvd_mul_right ..))).symm
  exact_mod_cast mul_left_cancel₀ hne (add_right_cancel (he.trans hv.symm))

/-- A count for the possible positive numerators over one denominator. -/
def NumeratorBound (N K : ℕ) : Prop :=
  ∀ (t : ℚ) (d : ℕ), 0 < d → d ≤ N → ∀ U : Finset ℕ,
    (∀ n ∈ U, 0 < n ∧ n ≤ N ∧ n.Coprime d ∧ Extra t ((n:ℚ)/d)) → U.card ≤ K

variable {K : ℕ}

private theorem repeated_numerators (N : ℕ) : NumeratorBound N ((repeated N).card + 2) :=
  fun t _ hd _ _ => unique_card (numerator_unique t hd 0)

private theorem numerator_card_of_bound (hb : NumeratorBound N K) (hd : 0 < d)
    (hS : ∀ x ∈ S, 0 < x ∧ height x ≤ N ∧ Extra t x ∧ x.den = d) :
    S.card ≤ K := by
  rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp
  have hxd : d ≤ N := by
    rw [← (hS _ hx).2.2.2]
    exact (height_iff.mp (hS _ hx).2.1).2
  let f := fun x : ℚ => x.num.natAbs
  have hi : Set.InjOn f S := by
    intro x hx y hy he
    obtain ⟨hl,_,_,h₁⟩ := hS x hx
    obtain ⟨hr,_,_,h₂⟩ := hS y hy
    dsimp [f] at he
    rw [← UnitPreimages.repr hl,← UnitPreimages.repr hr,he,h₁,h₂]
  rw [← card_image_of_injOn hi]
  apply hb t d hd hxd
  intro n hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨hl,hu,hv,rfl⟩ := hS x hx
  exact ⟨Int.natAbs_pos.mpr (Rat.num_pos.mpr hl).ne',(height_iff.mp hu).1,x.reduced,
    by simpa only [f,UnitPreimages.repr hl] using hv⟩

private theorem positive_card_of_bound (hb : NumeratorBound N K)
    (hS : ∀ x ∈ S, 0 < x ∧ height x ≤ N ∧ Extra t x) :
    S.card ≤ Counting.count (fun n => n ∣ D n) N * K := by
  have he := card_eq_sum_card_fiberwise (s := S) (t := S.image Rat.den) (f := Rat.den)
    (fun _ h => mem_image_of_mem _ h)
  rw [he]
  refine (sum_le_sum (g := fun _ => K) ?_).trans ?_
  · intro d hd
    obtain ⟨x,_,rfl⟩ := mem_image.mp hd
    apply numerator_card_of_bound (t := t) hb x.den_pos
    intro y hy
    obtain ⟨hy,hd⟩ := mem_filter.mp hy
    exact ⟨(hS y hy).1,(hS y hy).2.1,(hS y hy).2.2,hd⟩
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (denominator_card (N := N) (t := t)
    (fun x hx => ⟨(hS x hx).1,(hS x hx).2.1,(hS x hx).2.2.1⟩))

/-- Pass from a numerator estimate to both signs, paying for the
possible denominators once and adding the input zero separately. -/
theorem signed_card_of_bound (hb : NumeratorBound N K)
    (hS : ∀ x ∈ S, height x ≤ N ∧ Extra t x) :
    S.card ≤ 2 * Counting.count (fun n => n ∣ D n) N * K + 1 := by
  let P := S.filter (0 < ·)
  let M := S.filter (· < 0)
  have hpos := positive_card_of_bound (t := t) (S := P) hb
    (fun x hx => ⟨(mem_filter.mp hx).2,hS x (mem_filter.mp hx).1⟩)
  have hneg := positive_card_of_bound (t := -t) (S := M.image Neg.neg) hb (fun x hx => by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,hl⟩ := mem_filter.mp hy
    exact ⟨neg_pos.mpr hl,by rw [height_neg]; exact (hS y hy).1,(hS y hy).2.neg⟩)
  rw [card_image_of_injective _ neg_injective] at hneg
  have hc : S ⊆ insert 0 (P ∪ M) := by
    intro x hx
    rcases lt_trichotomy 0 x with hl|hl|hl
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩))
    · exact mem_insert.mpr (.inl hl.symm)
    exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hx,hl⟩))
  have hsum := (card_le_card hc).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) 1))
  rw [mul_assoc,two_mul]
  exact hsum.trans (Nat.add_le_add_right (Nat.add_le_add hpos hneg) _)

theorem numerator_card_finite (hd : 0 < d)
    (hS : ∀ x ∈ S, 0 < x ∧ height x ≤ N ∧ Extra t x ∧ x.den = d) :
    S.card ≤ (repeated N).card + 2 :=
  numerator_card_of_bound (repeated_numerators N) hd hS

theorem positive_card_finite (hS : ∀ x ∈ S, 0 < x ∧ height x ≤ N ∧ Extra t x) :
    S.card ≤ Counting.count (fun n => n ∣ D n) N * ((repeated N).card + 2) :=
  positive_card_of_bound (repeated_numerators N) hS

theorem signed_card_finite (hS : ∀ x ∈ S, height x ≤ N ∧ Extra t x) :
    S.card ≤ 2 * Counting.count (fun n => n ∣ D n) N * ((repeated N).card + 2) + 1 :=
  signed_card_of_bound (repeated_numerators N) hS

theorem signed_card_refined :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ, ∀ S : Finset ℚ,
      (∀ x ∈ S, height x ≤ N ∧ Extra t x) →
      (S.card:ℝ) ≤ N * exp (-saving N + 229*lossScale N) := by
  filter_upwards [eventually_ge_atTop 4,lossScale_top.eventually (eventually_ge_atTop 6),
    self_power_bound Affine.removes_self_powers,repeated_bound] with N hn hu hb hr t S hS
  have ht : 1 ≤ ((repeated N).card:ℝ) := by
    have h₄ : 4 ∈ repeated N := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide,hn⟩,by
        change (2^2 : ℕ).maxPrimeFac^2 ∣ 2^2
        rw [Nat.maxPrimeFac_pow (by decide),Nat.prime_two.maxPrimeFac_eq_self]⟩
    exact_mod_cast card_pos.mpr ⟨4,h₄⟩
  have he : 7 ≤ exp (lossScale N) := by linarith [add_one_le_exp (lossScale N)]
  have hs := Nat.cast_le (α := ℝ) |>.mpr (signed_card_finite hS)
  push_cast at hs
  let C := exp (194*lossScale N)
  have hc : 1 ≤ C := one_le_exp_iff.mpr (by linarith)
  calc
    _ ≤ 2 * C * (((repeated N).card:ℝ) + 2) + 1 := hs.trans (by gcongr)
    _ ≤ exp (lossScale N) * C * (repeated N).card := by
      have h₁ := mul_le_mul_of_nonneg_left ht (zero_le_one.trans hc)
      have h₂ := mul_le_mul_of_nonneg_right he
        (show 0 ≤ C * ((repeated N).card:ℝ) by unfold C; positivity)
      linarith only [h₁,h₂,hc]
    _ ≤ exp (lossScale N) * C * (N * exp (-saving N + 34*lossScale N)) := by
      exact mul_le_mul_of_nonneg_left hr (by unfold C; positivity)
    _ ≤ _ := by
      unfold C
      rw [mul_left_comm,← exp_add,← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

theorem signed_card_strong :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ, ∀ S : Finset ℚ,
      (∀ x ∈ S, height x ≤ N ∧ Extra t x) →
      (S.card:ℝ) ≤ N * exp (-(√2 * ivicScale N)) := by
  filter_upwards [signed_card_refined,saving_slack (by norm_num : (0:ℝ) < 229)] with N h he t S hs
  exact (h t S hs).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity))

theorem signed_card (hb : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ, ∀ S : Finset ℚ,
      (∀ x ∈ S, height x ≤ N ∧ Extra t x) →
      (S.card:ℝ) ≤ N * exp (-(B*rootLog N)) := by
  filter_upwards [signed_card_strong,
    loglog_top.eventually (eventually_ge_atTop (B^2))] with N h hl t S hS
  have hB := (le_sqrt hb.le ((sq_nonneg B).trans hl)).mpr hl
  refine (h t S hS).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
  rw [neg_le_neg_iff]
  have hu : B * rootLog N ≤ ivicScale N := by
    rw [ivicScale_eq,mul_comm B]
    exact mul_le_mul_of_nonneg_left hB (by unfold rootLog; positivity)
  exact hu.trans (le_mul_of_one_le_left (sqrt_nonneg _) (one_le_sqrt.mpr (by norm_num)))

theorem positive_card (hb : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ, ∀ S : Finset ℚ,
      (∀ x ∈ S, 0 < x ∧ height x ≤ N ∧ Extra t x) →
      (S.card:ℝ) ≤ N * exp (-(B*rootLog N)) :=
  (signed_card hb).mono fun _ h t S hS => h t S fun x hx => (hS x hx).2

theorem numerator_card (hb : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ, ∀ d : ℕ, 0 < d → ∀ S : Finset ℚ,
      (∀ x ∈ S, 0 < x ∧ height x ≤ N ∧ Extra t x ∧ x.den = d) →
      (S.card:ℝ) ≤ N * exp (-(B*rootLog N)) :=
  (positive_card hb).mono fun _ h t _ _ S hS => h t S
    fun x hx => ⟨(hS x hx).1,(hS x hx).2.1,(hS x hx).2.2.1⟩

end

end ArithmeticDerivative.RationalFibers
