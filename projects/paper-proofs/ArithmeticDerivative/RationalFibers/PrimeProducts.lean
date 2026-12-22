module

public import ArithmeticDerivative.RationalFibers.Asymptotic
import NumberTheory.RationalHeight.Bounds

/-!
# A lower bound for the maximum remainder

Among products of two primes at most the square root of the height
bound, the derivative takes at most twice that many distinct integer
values. Every such input lies outside the main term.
-/

public section
namespace ArithmeticDerivative.RationalFibers

open NumberTheory.RationalHeight Finset Filter Real

private theorem product_count (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    P.card^2 ≤ 2*((P ×ˢ P).image (fun a => a.1*a.2)).card := by
  let f : ℕ × ℕ → ℕ := fun a => a.1*a.2
  let S := (P ×ˢ P).image f
  have he := card_eq_sum_card_fiberwise (s := P ×ˢ P) (t := S) (f := f)
    (fun _ ha => mem_image_of_mem _ ha)
  rw [sq,← card_product,he]
  refine (sum_le_sum (g := fun _ => 2) ?_).trans_eq ?_
  · intro n hn
    obtain ⟨⟨p,q⟩,hm,rfl⟩ := mem_image.mp hn
    have hp' := hp _ (mem_product.mp hm).1
    have hq' := hp _ (mem_product.mp hm).2
    have hsub : {a ∈ P ×ˢ P | f a = f (p,q)} ⊆ {(p,q),(q,p)} := by
      rintro ⟨a,b⟩ hab
      obtain ⟨hab,he⟩ := mem_filter.mp hab
      have ha := hp _ (mem_product.mp hab).1
      change a*b = p*q at he
      have hd : a ∣ p*q := ⟨b,he.symm⟩
      rcases ha.dvd_mul.mp hd with h|h
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha hp').mp h
        obtain rfl := Nat.eq_of_mul_eq_mul_left ha.pos he
        exact mem_insert_self ..
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha hq').mp h
        rw [mul_comm p] at he
        obtain rfl := Nat.eq_of_mul_eq_mul_left ha.pos he
        exact mem_insert_of_mem (mem_singleton_self _)
    exact (card_le_card hsub).trans ((card_insert_le ..).trans (by simp))
  · rw [sum_const,smul_eq_mul,mul_comm]

/-- An explicit finite bound that uses no asymptotic estimate for primes. -/
theorem prime_product_remainder {N k : ℕ} (hk : 2 ≤ k) (hn : k*k ≤ N) :
    ∃ m : ℕ, 1 < m ∧ m ≤ 2*k ∧ (primes 1 k).card^2 ≤ 4*k*remainder m N := by
  let P := primes 1 k
  let S := (P ×ˢ P).image (fun a => a.1*a.2)
  let I := Ioc 1 (2*k)
  have hP (p) (hp : p ∈ P) : Nat.Prime p ∧ p ≤ k := by
    simpa only [one_mul] using (mem_primes one_pos).mp hp
  have data (n) (hs : n ∈ S) : 0 < n ∧ n ≤ N ∧ D n ∈ I := by
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hs
    obtain ⟨hp,hl⟩ := hP _ (mem_product.mp hpq).1
    obtain ⟨hq,hr⟩ := hP _ (mem_product.mp hpq).2
    refine ⟨Nat.mul_pos hp.pos hq.pos,(Nat.mul_le_mul hl hr).trans hn,mem_Ioc.mpr ?_⟩
    simp only [D_mul,D_prime hp,D_prime hq,one_mul,mul_one]
    have := hp.two_le
    omega
  obtain ⟨m,hm,hmax⟩ := I.exists_max_image (fun j => remainder j N)
    ⟨2,mem_Ioc.mpr (by omega)⟩
  refine ⟨m,(mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2,?_⟩
  have bound : S.card ≤ 2*k*remainder m N := by
    rw [card_eq_sum_card_fiberwise (s := S) (t := I) (f := D) (fun n hn => (data n hn).2.2)]
    refine (sum_le_sum (g := fun _ => remainder m N) ?_).trans ?_
    · intro j hj
      refine le_trans ?_ (hmax j hj)
      have hi : ¬Active j := by
        rintro ⟨_,he⟩
        rw [Dq_natCast] at he
        exact (Nat.cast_ne_zero.mpr (D_pos (mem_Ioc.mp hj).1).ne') he
      rw [remainder,main,ite_eq_right (fun h => hi h.1),sdiff_empty]
      refine card_le_card_of_injOn (Nat.cast : ℕ → ℚ) ?_ Rat.natCast_injective.injOn
      intro n h
      obtain ⟨hn,hj⟩ := mem_filter.mp h
      obtain ⟨hn,hl,_⟩ := data n hn
      exact mem_fiber.mpr ⟨by rwa [height_nat hn],by rw [Dq_natCast,hj]⟩
    · rw [sum_const,smul_eq_mul,Nat.card_Ioc]
      exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
  exact (product_count P (fun p hp => (hP p hp).1)).trans
    ((Nat.mul_le_mul_left 2 bound).trans_eq (by ring))

/-- For every large N some integer target has remainder at least
√N/(8 log² N). This lower bound concerns a target that can vary with N. -/
theorem large_remainder :
    ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, 1 < m ∧ m ≤ 2*N.sqrt ∧
      √(N:ℝ) / (8*(log N)^2) ≤ (remainder m N:ℝ) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((primes_limit 1).eventually
    (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1/(↑(1:ℕ):ℝ))))
  filter_upwards [eventually_ge_atTop (K*K),eventually_ge_atTop 4] with N hN hn
  let k := N.sqrt
  have hk : 2 ≤ k := Nat.le_sqrt.mpr hn
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn' : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hπ := hK k (Nat.le_sqrt.mpr hN)
  rw [← mul_div_assoc,lt_div_iff₀ hk'] at hπ
  have hl : (k:ℝ) ≤ (primes 1 k).card * log N := calc
    _ ≤ (primes 1 k).card * log ((k:ℝ)*k) := by
      rw [Real.log_mul hk'.ne' hk'.ne']
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) (by exact_mod_cast Nat.sqrt_le N)) (by positivity)
  obtain ⟨m,hm,hb,he⟩ := prime_product_remainder hk (Nat.sqrt_le N)
  refine ⟨m,hm,hb,?_⟩
  have hsq : ((primes 1 k).card:ℝ)^2 ≤ 4*k*remainder m N := by exact_mod_cast he
  have hu : (k:ℝ) ≤ 4*remainder m N*(log N)^2 := by
    apply le_of_mul_le_mul_left _ hk'
    rw [← sq]
    apply (pow_le_pow_left₀ hk'.le hl 2).trans
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (by ring)
  have hs : √(N:ℝ) ≤ 2*k := by
    apply (sqrt_le_left (by positivity)).mpr
    have h : (N:ℝ) ≤ ((k:ℝ)+1)^2 := by
      rw [sq]
      exact_mod_cast (Nat.lt_succ_sqrt N).le
    exact h.trans (pow_le_pow_left₀ (by positivity) (by
      linarith [show (2:ℝ) ≤ k by exact_mod_cast hk]) _)
  rw [div_le_iff₀ (by have := log_pos hn'; positivity)]
  linarith

end ArithmeticDerivative.RationalFibers
