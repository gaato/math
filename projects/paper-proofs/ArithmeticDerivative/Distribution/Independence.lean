module

public import ArithmeticDerivative.Distribution.Factors

/-!
# Joint densities at arbitrary prime powers

The inductive invariant allows extra coprimality restrictions and an
arbitrary translate of D(n)/n. Removing one prime power preserves the
invariant at all other primes.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Distribution

open NumberTheory.Distribution
open Finset Filter

/-- Test s on unrestricted inputs and m on units, with disjoint support. -/
def Law (s : ℕ) (a : ℝ) : Prop :=
  ∀ B m t : ℕ, 0 < B → m ∣ B → B.Coprime s →
    Density (fun n => B.Coprime n ∧ m*s ∣ shift t n) (unitMass B / m * a)

theorem law_one : Law 1 1 := by
  intro B m t hb hB _
  simpa only [mul_one] using density_of_mean (hits_mean hb hB t)

variable {p s m B j k : ℕ} {a : ℝ}

theorem Law.density (h : Law s a) (t : ℕ) :
    Density (fun n => s ∣ D n + t*n) a := by
  simpa [unitMass,shift] using h 1 1 t one_pos (dvd_refl _) (Nat.coprime_one_left _)

private theorem mass_mul (hp : p.Prime) (hb : B.Coprime p) (k : ℕ) :
    unitMass (B*p^(k+1)) = unitMass B * (1-1/(p:ℝ)) := by
  rw [unitMass,unitMass,Nat.totient_mul (hb.pow_right _),Nat.totient_prime_pow hp
    (Nat.succ_pos _),Nat.succ_sub_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_sub hp.one_le,Nat.cast_one,pow_succ]
  have := hp.pos
  have he : B ≠ 0 := by
    rintro rfl
    exact hp.ne_one (by simpa using hb)
  field_simp

private theorem exact_stratum (h : Law s a) (hp : p.Prime) (hb : 0 < B) (hB : m ∣ B)
    (hbs : B.Coprime s) (hbp : B.Coprime p) (hps : p.Coprime s) (hj : j ≤ k) (t : ℕ) :
    Density (fun n => (B.Coprime n ∧ m*s*p^k ∣ shift t n) ∧ p^j ∣ n ∧ ¬p^(j+1) ∣ n)
      (if p ∣ j then (unitMass B / m * a) * ((1-1/(p:ℝ))/(p:ℝ)^k) else 0) := by
  have eq (u : ℕ) : ((B.Coprime (p^j*u) ∧ m*s*p^k ∣ shift t (p^j*u)) ∧
      p^j ∣ p^j*u ∧ ¬p^(j+1) ∣ p^j*u) ↔ p ∣ j ∧
      (B*p^(k-j+1)).Coprime u ∧ (m*p^(k-j))*s ∣ shift (t+j/p) u := by
    rw [Nat.coprime_mul_iff_right,and_iff_right (hbp.pow_right j),
      and_iff_right (dvd_mul_right _ _),pow_succ p j,Nat.mul_dvd_mul_iff_left (pow_pos hp.pos j),
      Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _),
      hp.coprime_iff_not_dvd,mul_right_comm m _ s]
    by_cases hu : p ∣ u
    · simp [hu]
    rw [shift_power_iff hp hu hj]
    tauto
  split
  next hdiv =>
    have hc : m*p^(k-j) ∣ B*p^(k-j+1) :=
      Nat.mul_dvd_mul hB (pow_dvd_pow _ (Nat.le_succ _))
    have hs := h _ _ (t+j/p) (Nat.mul_pos hb (pow_pos hp.pos _)) hc
      (hbs.mul_left (hps.pow_left _))
    rw [mass_mul hp hbp] at hs
    have hv : (unitMass B * (1-1/(p:ℝ)) / ↑(m*p^(k-j)) * a)/(p^j:ℕ) =
        (unitMass B/m*a)*((1-1/(p:ℝ))/(p:ℝ)^k) := by
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,show (p:ℝ)^k = (p:ℝ)^(k-j)*(p:ℝ)^j by
        rw [← pow_add,Nat.sub_add_cancel hj]]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [← hv]
    exact hs.on_multiples (pow_pos hp.pos _) (fun _ hn => hn.2.1)
      (fun u => (eq u).trans (and_iff_right hdiv))
  next hdiv =>
    have hz : Density (fun _ => False) 0 := by
      exact (tendsto_const_nhds (x := (0:ℝ))).congr fun _ => by simp [freq]
    refine hz.congr fun n => iff_of_false id ?_
    intro hn
    obtain ⟨u,hu⟩ := hn.2.1
    exact hdiv ((eq u).mp (hu ▸ hn)).1

private theorem high_stratum (h : Law s a) (hs : 0 < s) (hp : p.Prime) (hb : 0 < B)
    (hB : m ∣ B) (hbs : B.Coprime s) (hbp : B.Coprime p) (hps : p.Coprime s) (k t : ℕ) :
    Density (fun n => (B.Coprime n ∧ m*s*p^k ∣ shift t n) ∧ p^(k+1) ∣ n)
      (unitMass B / m * a / (p:ℝ)^(k+1)) := by
  have hc : (m*s).Coprime p := (hbp.of_dvd_left hB).mul_left hps.symm
  have hm := Nat.mul_pos (Nat.pos_of_dvd_of_pos hB hb) hs
  obtain ⟨v,hv⟩ := shift_scale hm (hc.pow_right (k+1)) t
  rw [← Nat.cast_pow]
  refine (h B m v hb hB hbs).on_multiples (pow_pos hp.pos _) (fun _ hn => hn.2) ?_
  intro u
  have hd : p^k ∣ shift t (p^(k+1)*u) := by
    have hh : p^(k+1) ∣ p^(k+1)*u := dvd_mul_right _ _
    exact dvd_add (derivative_dvd hh)
      (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow p (Nat.le_succ _)) hh) _)
  have hiff : m*s*p^k ∣ shift t (p^(k+1)*u) ↔ m*s ∣ shift t (p^(k+1)*u) :=
    ⟨fun h => dvd_trans (dvd_mul_right _ _) h,
     fun h => (hc.pow_right k).mul_dvd_of_dvd_of_dvd h hd⟩
  rw [and_iff_left (dvd_mul_right _ _),Nat.coprime_mul_iff_right,and_iff_right (hbp.pow_right _),
    hiff,hv]

/-- The extra contribution appears once per complete group of p exponents. -/
def localMass (p k : ℕ) : ℝ :=
  (1 + (1-1/(p:ℝ)) * ↑(k/p)) / (p:ℝ)^k

private theorem count_exponents (hp : 0 < p) (k : ℕ) (b : ℝ) :
    (∑ j ∈ range (k+1), if p ∣ j then b else 0) = (↑(k/p)+1:ℝ) * b := by
  have h : ⌊(k:ℝ)/p⌋₊ = k/p := by
    apply le_antisymm
    · rw [Nat.le_div_iff_mul_le hp]
      exact_mod_cast (le_div_iff₀ (by positivity : (0:ℝ) < p)).mp
        (Nat.floor_le (by positivity : (0:ℝ) ≤ (k:ℝ)/p))
    rw [Nat.le_floor_iff (by positivity)]
    exact Nat.cast_div_le
  have he : range (k+1) = Icc 0 k := by ext; simp
  rw [he,← add_sum_Ioc_eq_sum_Icc (f := fun j => if p ∣ j then b else 0) (Nat.zero_le k),
    ← sum_filter,sum_multiples hp,h]
  simp [add_mul,add_comm]

theorem Law.mul_power (h : Law s a) (hs : 0 < s) (hp : p.Prime) (hps : p.Coprime s)
    (hk : 0 < k) : Law (s*p^k) (a * localMass p k) := by
  intro B m t hb hB hc
  rw [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff hk] at hc
  obtain ⟨hbs,hbp⟩ := hc
  have he := density_by_power (K := k+1) (p := p)
    (fun j hj => exact_stratum h hp hb hB hbs hbp hps (Nat.le_of_lt_succ hj) t)
    (high_stratum h hs hp hb hB hbs hbp hps k t)
  rw [count_exponents hp.pos] at he
  rw [← mul_assoc m]
  convert he using 1
  unfold localMass
  have := hp.pos
  have := Nat.pos_of_dvd_of_pos hB hb
  field_simp
  ring

theorem power_density (hp : p.Prime) (k t : ℕ) :
    Density (fun n => p^k ∣ D n + t*n) (localMass p k) := by
  by_cases hk : 0 < k
  · simpa only [one_mul] using
      (law_one.mul_power one_pos hp (Nat.coprime_one_right _) hk).density t
  simpa [show k = 0 by omega,localMass] using law_one.density t

theorem product_coprime {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q) (hp : p.Prime)
    (h : p ∉ S) (e : ℕ → ℕ) : p.Coprime (∏ q ∈ S, q^e q) := by
  rw [Nat.coprime_prod_right_iff]
  exact fun q hq => ((Nat.coprime_primes hp (hS _ hq)).mpr
    (ne_of_mem_of_not_mem hq h).symm).pow_right _

theorem joint_law (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (e : ℕ → ℕ) (he : ∀ q ∈ S, 0 < e q) :
    Law (∏ q ∈ S, q^e q) (∏ q ∈ S, localMass q (e q)) := by
  induction S using Finset.induction_on with
  | empty => simpa using law_one
  | @insert q S hq ih =>
    have hp := hS q (mem_insert_self _ _)
    have hs : ∀ p ∈ S, Nat.Prime p := fun p h => hS p (mem_insert_of_mem h)
    have h₀ := he q (mem_insert_self _ _)
    have he' : ∀ p ∈ S, 0 < e p := fun p h => he p (mem_insert_of_mem h)
    rw [prod_insert hq, prod_insert hq, mul_comm, mul_comm (localMass _ _)]
    exact (ih hs he').mul_power (prod_pos fun p h => pow_pos (hs p h).pos _)
      hp (product_coprime hs hp hq e) h₀

theorem joint_density (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (e : ℕ → ℕ) (he : ∀ q ∈ S, 0 < e q) (t : ℕ) :
    Density (fun n => (∏ q ∈ S, q^e q) ∣ D n + t*n)
      (∏ q ∈ S, localMass q (e q)) :=
  (joint_law S hS e he).density t

end ArithmeticDerivative.Distribution
