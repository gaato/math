module

public import NumberTheory.Counting.SelfPowers.PrimeScale
public import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Products of prime self-powers without repeated representations

Allow repeated factors. Use nondecreasing prime indices to count
each product once. A fixed shift b of every index removes an initial
segment of the primes, so the remaining products can avoid prescribed
prime divisors.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.SelfPowers

open Real Filter Topology Finset PrimeSeries
open scoped Classical

variable {i b d a k N : ℕ} {xs ys : List ℕ}

def product (b : ℕ) (xs : List ℕ) :=
  (xs.map fun i => p (i+b) ^ p (i+b)).prod

theorem product_cons (b i : ℕ) (xs : List ℕ) :
    product b (i::xs) = p (i+b) ^ p (i+b) * product b xs := rfl

theorem product_pos (b : ℕ) (xs : List ℕ) : 0 < product b xs := by
  induction xs with
  | nil => exact one_pos
  | cons i xs ih => exact Nat.mul_pos (pow_pos (prime _).pos _) ih

theorem prime_dvd : p (i+b) ∣ product b xs ↔ i ∈ xs := by
  induction xs with
  | nil => simp [product,(prime _).not_dvd_one]
  | cons j xs ih =>
    rw [product_cons,(prime _).dvd_mul,ih,List.mem_cons]
    refine or_congr ?_ Iff.rfl
    exact ⟨fun h => Nat.add_right_cancel (p_strict.injective
      ((Nat.prime_dvd_prime_iff_eq (prime _) (prime _)).mp ((prime _).dvd_of_dvd_pow h))),
      fun e => e ▸ dvd_pow_self _ (prime _).ne_zero⟩

theorem product_inj (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·))
    (he : product b xs = product b ys) : xs = ys := by
  have hw (i : ℕ) : i ∈ xs ↔ i ∈ ys := by rw [← prime_dvd (b := b),he,prime_dvd]
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons j ys => simpa using (hw j).mpr (by simp)
  | cons i xs ih =>
    cases ys with
    | nil => simpa using (hw i).mp (by simp)
    | cons j ys =>
      obtain ⟨hx',hx''⟩ := List.pairwise_cons.mp hx
      obtain ⟨hy',hy''⟩ := List.pairwise_cons.mp hy
      have h₁ := (hw j).mpr (by simp)
      have h₂ := (hw i).mp (by simp)
      have hij : i = j := by
        apply le_antisymm
        · exact (List.mem_cons.mp h₁).elim (fun h => h.ge) (hx' _)
        exact (List.mem_cons.mp h₂).elim (fun h => h.ge) (hy' _)
      subst j
      rw [product_cons,product_cons] at he
      have h := Nat.eq_of_mul_eq_mul_left (pow_pos (prime _).pos _) he
      have hh (l : ℕ) : l ∈ xs ↔ l ∈ ys := by rw [← prime_dvd (b := b),h,prime_dvd]
      exact congrArg (i :: ·) (ih hx'' hy'' h hh)

theorem avoids (ha : 0 < a) (xs : List ℕ) : a.Coprime (product a xs) := by
  induction xs with
  | nil => exact Nat.coprime_one_right _
  | cons i xs ih =>
    have hp : a < p (i+a) :=
      lt_of_lt_of_le (by omega : a < i+a+2) (Nat.add_two_le_nth_prime (i+a))
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _
      ((prime _).coprime_iff_not_dvd.mpr (fun h => hp.not_ge (Nat.le_of_dvd ha h))).symm) ih

def Factors (d k : ℕ) : Prop :=
  ∃ qs : List ℕ, qs.length = k ∧ (∀ q ∈ qs, q.Prime) ∧ d = (qs.map fun q => q^q).prod

theorem product_factors (b : ℕ) (xs : List ℕ) : Factors (product b xs) xs.length := by
  refine ⟨xs.map (fun i => p (i+b)),List.length_map _,?_,by simp [product,Function.comp_def]⟩
  simpa only [List.forall_mem_map] using (fun i _ => prime (i+b) : ∀ i ∈ xs, (p (i+b)).Prime)

theorem sorted_product (h : Factors d k) :
    ∃ xs : List ℕ, xs.length = k ∧ xs.Pairwise (· ≤ ·) ∧ product 0 xs = d := by
  obtain ⟨ps,hp,hq,rfl⟩ := h
  let xs := ps.map (Nat.count Nat.Prime)
  let ys := xs.mergeSort (fun i j => decide (i ≤ j))
  have hy : ys.Perm xs := List.mergeSort_perm ..
  refine ⟨ys,hy.length_eq.trans ((List.length_map _).trans hp),?_,?_⟩
  · exact List.sortedLE_mergeSort.pairwise
  unfold product
  apply (hy.map _).prod_eq.trans
  rw [show xs = _ from rfl,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro q hq'
  simp [p,Nat.nth_count (hq _ hq')]

def products (a k N : ℕ) :=
  (Ioc 0 N).filter fun d => a.Coprime d ∧ Factors d k

theorem mem_products : d ∈ products a k N ↔ d ≤ N ∧ a.Coprime d ∧ Factors d k := by
  rw [products,mem_filter,mem_Ioc]
  refine ⟨fun h => ⟨h.1.2,h.2⟩,fun ⟨hl,hc,h⟩ => ⟨⟨?_,hl⟩,hc,h⟩⟩
  obtain ⟨xs,_,_,rfl⟩ := sorted_product h
  exact product_pos ..

theorem product_cost (N b : ℕ) (xs : List ℕ) :
    (xs.map fun i => cost N (i+b)).sum = log (product b xs)/log N := by
  induction xs with
  | nil => simp [product]
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,ih,product_cons,Nat.cast_mul,Nat.cast_pow,
      log_mul (pow_ne_zero _ (p_pos _).ne') (Nat.cast_ne_zero.mpr (product_pos ..).ne'),
      log_pow,add_div,cost]

end NumberTheory.Counting.SelfPowers
