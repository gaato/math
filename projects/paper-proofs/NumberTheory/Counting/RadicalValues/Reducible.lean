module

public import NumberTheory.Counting.RadicalValues.PolynomialGrowth
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small radicals of reducible polynomial values

For pairwise coprime divisors over ℚ, resultants bound the overlap of
their radicals. Counting inputs for the smallest radical works without
a power-equation estimate or restrictions on the signs of the divisors.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues

open Finset Polynomial Real UniqueFactorizationMonoid
open scoped Classical

variable {F G : ℤ[X]} {σ : ℝ}

/-- A magnitude can arise from either sign of the polynomial value. -/
private theorem magnitude_fibre (hd : 0 < F.natDegree) (s : Finset ℕ) (m : ℕ) :
    (s.filter fun n => values F n = m).card ≤ 2 * F.natDegree := by
  have hd' := natDegree_pos_iff_degree_pos.mp hd
  let rootsAt (a : ℤ) := (F - C a).roots.toFinset
  have bound (a : ℤ) : (rootsAt a).card ≤ F.natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots_sub_C' hd')
  rw [two_mul]
  refine le_trans ?_ ((card_union_le (rootsAt m) (rootsAt (-m))).trans
    (Nat.add_le_add (bound _) (bound _)))
  apply card_le_card_of_injOn (fun n : ℕ => (n : ℤ))
  · intro n hn
    simpa only [mem_coe,rootsAt,mem_union,Multiset.mem_toFinset,mem_roots_sub_C hd'] using
      Int.natAbs_eq_iff.mp (mem_filter.mp hn).2
  · exact Nat.cast_injective.injOn

private theorem magnitude_growth (F : ℤ[X]) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, 0 < n → values F n ≤ B * n^F.natDegree := by
  refine ⟨(∑ i ∈ range (F.natDegree+1), (F.coeff i).natAbs) + 1,
    Nat.succ_pos _, fun n hn => ?_⟩
  rw [values,eval_eq_sum_range,add_mul,sum_mul]
  refine (Int.natAbs_sum_le ..).trans (le_trans ?_ (Nat.le_add_right ..))
  refine sum_le_sum fun i hi => ?_
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_of_lt_succ (mem_range.mp hi)))

/-- Keep either sign but exclude zero, which is outside the range of the radical sum. -/
private def magnitudeInputs (F : ℤ[X]) (X K : ℝ) :=
  (Icc 1 ⌊X⌋₊).filter fun n => 0 < values F n ∧ (radical (values F n) : ℕ) ≤ K

private theorem magnitude_count (hd : 0 < F.natDegree) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X K : ℝ, 1 ≤ X → 0 ≤ K →
      ((magnitudeInputs F X K).card : ℝ) ≤ C * X^σ * K := by
  obtain ⟨B,hB,growth⟩ := magnitude_growth F
  obtain ⟨A,hA,h⟩ := radical_sum (show 0 < σ / F.natDegree by positivity)
  refine ⟨2 * F.natDegree * A * (B:ℝ)^(σ / F.natDegree),by positivity,fun X K hx hk => ?_⟩
  let T := (B:ℝ) * X^F.natDegree
  have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hB) (one_le_pow₀ hx)
  let S := (Icc 1 ⌊T⌋₊).filter fun m : ℕ => (radical m : ℕ) ≤ K
  have maps : ∀ n ∈ magnitudeInputs F X K, values F n ∈ S := by
    intro n hn
    obtain ⟨hi,hv,hr⟩ := mem_filter.mp hn
    obtain ⟨hn,hx'⟩ := mem_Icc.mp hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hv,Nat.le_floor ?_⟩,hr⟩
    refine (Nat.cast_le.mpr (growth n hn)).trans ?_
    rw [Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      ((Nat.cast_le.mpr hx').trans (Nat.floor_le (by positivity))) _) (by positivity)
  have hc := card_le_mul_card_image_of_maps_to maps (2 * F.natDegree)
    (fun m _ => magnitude_fibre hd _ m)
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left ((h T ht).2 K hk) (by positivity)).trans ?_
  rw [show T = B * X^F.natDegree from rfl,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity),mul_div_cancel₀ _ (by positivity)]
  exact le_of_eq (by ring)

/-- Every common divisor of the two values divides the same nonzero resultant. -/
private theorem resultant_overlap (hd : 0 < F.natDegree)
    (hc : IsCoprime (F.map (Int.castRingHom ℚ)) (G.map (Int.castRingHom ℚ))) :
    0 < (F.resultant G).natAbs ∧
      ∀ n, (values F n).gcd (values G n) ≤ (F.resultant G).natAbs := by
  obtain ⟨hne,U,V,he⟩ := PolynomialRoots.resultant_certificate hd hc
  have hp := Int.natAbs_pos.mpr hne
  refine ⟨hp,fun n => Nat.le_of_dvd hp (Int.natCast_dvd.mp ?_)⟩
  let d := (values F n).gcd (values G n)
  have hf : (d : ℤ) ∣ F.eval (n : ℤ) := Int.natCast_dvd.mpr (Nat.gcd_dvd_left ..)
  have hg : (d : ℤ) ∣ G.eval (n : ℤ) := Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)
  have e := congrArg (Polynomial.eval (n : ℤ)) he
  rw [eval_add,eval_mul,eval_mul,eval_C] at e
  rw [← e]
  exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_left hg _)

variable {ι : Type*} {P : ℤ[X]}

/-- At each step compare the new factor with the whole product so far.
The resultant is fixed before the input is chosen. -/
private theorem product_overlap (F : ι → ℤ[X]) (hd : ∀ i, 0 < (F i).natDegree)
    (hc : Pairwise fun i j =>
      IsCoprime ((F i).map (Int.castRingHom ℚ)) ((F j).map (Int.castRingHom ℚ))) (s : Finset ι) :
    ∃ D : ℕ, 0 < D ∧ ∀ n, 0 < values (∏ i ∈ s, F i) n →
      (∏ i ∈ s, radical (values (F i) n)) ≤ D * radical (values (∏ i ∈ s, F i) n) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp [values]⟩
  | @insert i s hi ih =>
    obtain ⟨D,hD,bound⟩ := ih
    let G := ∏ j ∈ s, F j
    have cop : IsCoprime ((F i).map (Int.castRingHom ℚ)) (G.map (Int.castRingHom ℚ)) := by
      unfold G
      rw [Polynomial.map_prod]
      exact IsCoprime.prod_right fun j hj => hc (by rintro rfl; contradiction)
    obtain ⟨hr,overlap⟩ := resultant_overlap (hd i) cop
    refine ⟨D * ((F i).resultant G).natAbs,Nat.mul_pos hD hr,fun n hn => ?_⟩
    rw [prod_insert hi] at hn
    rw [prod_insert hi,prod_insert hi]
    have he : values (F i * G) n = values (F i) n * values G n := by
      simp only [values,eval_mul,Int.natAbs_mul]
    have ha : values (F i) n ∣ values (F i * G) n := by rw [he]; exact dvd_mul_right ..
    have hb : values G n ∣ values (F i * G) n := by rw [he]; exact dvd_mul_left ..
    have h := (Radicals.product_le_gcd_mul hn ha hb).trans (Nat.mul_le_mul_right _ (overlap n))
    refine (Nat.mul_le_mul_left _ (bound n (Nat.pos_of_dvd_of_pos hb hn))).trans ?_
    rw [mul_left_comm, mul_assoc D]
    exact Nat.mul_le_mul_left _ h

/-- Each integral factor divides P separately. Their product divides a power
of P, which has exactly the same radical at every nonzero value. -/
private theorem factor_cover [Fintype ι] [Nonempty ι] (F : ι → ℤ[X]) (hv : ∀ i, F i ∣ P)
    {D : ℕ} (hD : 0 < D)
    (bound : ∀ n, 0 < values (∏ i, F i) n →
      (∏ i, radical (values (F i) n)) ≤ D * radical (values (∏ i, F i) n))
    (X Y : ℝ) (hy : 1 ≤ Y) :
    radicalInputs P X Y ⊆ univ.biUnion fun i =>
      magnitudeInputs (F i) X ((D * Y) ^ (Fintype.card ι : ℝ)⁻¹) := by
  intro n hn
  obtain ⟨hi,hp,hr⟩ := mem_filter.mp hn
  have hp' : 0 < values P n := Int.natAbs_pos.mpr hp.ne'
  have hd (i : ι) : values (F i) n ∣ values P n := by
    obtain ⟨G,he⟩ := hv i
    rw [he,values,values,eval_mul,Int.natAbs_mul]
    exact dvd_mul_right ..
  have dvd : values (∏ i, F i) n ∣ values P n ^ Fintype.card ι := by
    rw [values,eval_prod,Int.natAbs_prod,← card_univ,← prod_const]
    exact prod_dvd_prod_of_dvd _ _ (fun i _ => hd i)
  have pos := pow_pos hp' (Fintype.card ι)
  have rd := radical_dvd_radical dvd pos.ne'
  rw [radical_pow _ Fintype.card_pos.ne'] at rd
  have h := (bound n (Nat.pos_of_dvd_of_pos dvd pos)).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.radical_pos _) rd))
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_mul,Nat.cast_prod] at h'
  have hle := h'.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  let K := (D * Y) ^ (Fintype.card ι : ℝ)⁻¹
  by_contra hnone
  have hlt (i : ι) (_ : i ∈ univ) : K < (radical (values (F i) n) : ℕ) := by
    by_contra! hsmall
    exact hnone (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
      ⟨hi,Nat.pos_of_dvd_of_pos (hd i) hp',hsmall⟩⟩)
  have lt := prod_lt_prod_of_nonempty₀ (fun _ _ => show 0 < K by unfold K; positivity)
    hlt univ_nonempty
  rw [prod_const,card_univ,show K ^ Fintype.card ι = D * Y from
    Real.rpow_inv_natCast_pow (by positivity) Fintype.card_pos.ne'] at lt
  exact (not_lt_of_ge hle) lt

open IsLocalization in
open scoped nonZeroDivisors in
/-- Lift the divisor, preserving divisibility in both coefficient rings. -/
private theorem lift_divisor {A : ℚ[X]} (ha : 0 < A.natDegree)
    (hv : A ∣ P.map (Int.castRingHom ℚ)) :
    ∃ H : ℤ[X], 0 < H.natDegree ∧ H ∣ P ∧ H.map (Int.castRingHom ℚ) ∣ A := by
  let φ := Int.castRingHom ℚ
  have hi : Function.Injective φ := Int.cast_injective
  let H := integerNormalization ℤ⁰ A
  obtain ⟨c,hc,e⟩ := integerNormalization_spec ℤ⁰ A
  have hn : φ c ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors φ hi hc
  have hm : H.map φ = C (φ c) * A := by
    rw [Algebra.smul_def,Polynomial.algebraMap_apply] at e
    exact e
  have hd : H.primPart.natDegree = A.natDegree := by
    rw [natDegree_primPart,← natDegree_map_eq_of_injective hi,hm,natDegree_C_mul hn]
  have hdvd : H.primPart.map φ ∣ A := by
    refine (Polynomial.map_dvd φ H.primPart_dvd).trans ?_
    rw [hm,C_mul_dvd hn]
  exact ⟨H.primPart,hd.symm ▸ ha,
    (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ H.isPrimitive_primPart).mpr
      (hdvd.trans hv),hdvd⟩

/-- Each of r pairwise coprime nonconstant rational divisors gives a share
of the radical budget. Neither the factors nor P need be separable. -/
theorem coprime_factor_count [Fintype ι] [Nonempty ι] (A : ι → ℚ[X])
    (hd : ∀ i, 0 < (A i).natDegree) (hv : ∀ i, A i ∣ P.map (Int.castRingHom ℚ))
    (hc : Pairwise fun i j => IsCoprime (A i) (A j)) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
      ((radicalInputs P X Y).card : ℝ) ≤ C * X^σ * Y^(1 / (Fintype.card ι : ℝ)) := by
  choose F hf hp ha using fun i => lift_divisor (hd i) (hv i)
  obtain ⟨D,hD,bound⟩ := product_overlap F hf
    (fun i j h => IsCoprime.mono (ha i) (ha j) (hc h)) univ
  choose B hB count using fun i => magnitude_count (hf i) hσ
  let a := (Fintype.card ι : ℝ)⁻¹
  have hb := sum_pos (fun i _ => hB i) univ_nonempty
  refine ⟨(∑ i, B i) * (D:ℝ)^a,by positivity,fun X Y hx hy => ?_⟩
  have h := (card_le_card (factor_cover F hp hD bound X Y hy)).trans card_biUnion_le
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_sum,one_div]
  refine (sum_le_sum (fun i _ => count i X ((D * Y)^a) hx (by positivity))).trans ?_
  rw [← sum_mul,← sum_mul,Real.mul_rpow (by positivity) (by positivity)]
  exact le_of_eq (by unfold a; ring)

/-- The square-root case needs only coprimality across the two factors. -/
theorem coprime_count {A B : ℚ[X]} (he : P.map (Int.castRingHom ℚ) = A * B)
    (ha : 0 < A.natDegree) (hb : 0 < B.natDegree) (hc : IsCoprime A B) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
      ((radicalInputs P X Y).card : ℝ) ≤ C * X^σ * √Y := by
  let J : Bool → ℚ[X] := fun i => if i then A else B
  have hd : ∀ i, 0 < (J i).natDegree := by
    rintro (_|_)
    · exact hb
    · exact ha
  have hv : ∀ i, J i ∣ P.map (Int.castRingHom ℚ) := by
    rw [he]
    rintro (_|_)
    · exact dvd_mul_left ..
    · exact dvd_mul_right ..
  have pair : Pairwise fun i j => IsCoprime (J i) (J j) := by
    rintro (_|_) (_|_) h
    · exact (h rfl).elim
    · exact hc.symm
    · exact hc
    · exact (h rfl).elim
  simpa only [Real.sqrt_eq_rpow,Fintype.card_bool,Nat.cast_ofNat] using
    coprime_factor_count J hd hv pair hσ

/-- Recover the separable rational factorization in the main theorem. -/
theorem rational_factor_count {A B : ℚ[X]}
    (he : P.map (Int.castRingHom ℚ) = A * B) (ha : 0 < A.natDegree) (hb : 0 < B.natDegree)
    (hs : (P.map (Int.castRingHom ℚ)).Separable) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
      ((radicalInputs P X Y).card : ℝ) ≤ C * X^σ * √Y := by
  rw [he] at hs
  exact coprime_count he ha hb hs.isCoprime hσ

/-- In particular, a separable product of two nonconstant integer
polynomials admits this bound without a power-equation estimate. -/
theorem reducible_count (hf : 0 < F.natDegree) (hg : 0 < G.natDegree)
    (hs : ((F*G).map (Int.castRingHom ℚ)).Separable) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
      ((radicalInputs (F*G) X Y).card : ℝ) ≤ C * X^σ * √Y := by
  have hi : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  refine rational_factor_count (Polynomial.map_mul (Int.castRingHom ℚ)) ?_ ?_ hs hσ
  · rwa [natDegree_map_eq_of_injective hi]
  · rwa [natDegree_map_eq_of_injective hi]

end NumberTheory.Counting.RadicalValues
