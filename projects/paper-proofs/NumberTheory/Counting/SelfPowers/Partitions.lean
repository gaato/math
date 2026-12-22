module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Counting nondecreasing lists with bounded sum

Removing the least entry and subtracting it from each remaining entry
gives a recursion with step k at length k. Rounding each step in both
directions compares k! copies of the set to ordinary simplices.
-/

@[expose] public section
namespace NumberTheory.Counting.SelfPowers
open Finset

def lift (i : ℕ) (xs : List ℕ) := i :: xs.map (· + i)

theorem lift_sum (i : ℕ) (xs : List ℕ) :
    (lift i xs).sum = xs.sum + (xs.length+1)*i := by
  have hh : (xs.map (· + i)).sum = xs.sum + xs.length*i := by
    simp
  rw [lift,List.sum_cons,hh]
  ring

theorem lift_sorted (i : ℕ) {xs : List ℕ} (hs : xs.Pairwise (· ≤ ·)) :
    (lift i xs).Pairwise (· ≤ ·) := by
  simp only [lift,List.pairwise_cons,List.forall_mem_map,List.pairwise_map]
  exact ⟨fun _ _ => Nat.le_add_left .., hs.imp fun h => Nat.add_le_add_right h _⟩

/-- Nondecreasing lists of k natural numbers with sum at most N. -/
def parts : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | k+1, N => (range (N/(k+1)+1)).biUnion fun i =>
      (parts k (N-(k+1)*i)).image (lift i)

theorem mem_parts {k N : ℕ} {xs : List ℕ} :
    xs ∈ parts k N ↔ xs.length = k ∧ xs.Pairwise (· ≤ ·) ∧ xs.sum ≤ N := by
  induction k generalizing N xs with
  | zero =>
    cases xs <;> simp [parts]
  | succ k ih =>
    simp only [parts,mem_biUnion,mem_image,mem_range,Nat.lt_succ_iff,
      Nat.le_div_iff_mul_le (Nat.succ_pos k),Nat.succ_eq_add_one,ih]
    constructor
    · rintro ⟨i,hi,ys,⟨hlen,hs,hv⟩,rfl⟩
      rw [Nat.mul_comm] at hi
      refine ⟨by simp [lift,hlen],lift_sorted _ hs,?_⟩
      rw [lift_sum,hlen]
      omega
    cases xs with
    | nil => simp
    | cons i xs =>
      simp only [List.length_cons,Nat.succ.injEq,List.pairwise_cons]
      rintro ⟨hl,⟨hlo,hs⟩,hb⟩
      let ys := xs.map (· - i)
      have he : lift i ys = i :: xs := by
        rw [lift,show ys = _ from rfl,List.map_map]
        congr 1
        conv_rhs => rw [← List.map_id xs]
        exact List.map_congr_left (fun x hx => Nat.sub_add_cancel (hlo x hx))
      rw [← he,lift_sum] at hb
      have hy : ys.length = k := by simp [ys,hl]
      rw [hy] at hb
      exact ⟨i,by rw [mul_comm]; omega,ys,⟨hy,
        hs.map _ (fun _ _ h => Nat.sub_le_sub_right h _),by omega⟩,he⟩

theorem parts_step (k N : ℕ) :
    (parts (k+1) N).card = ∑ i ∈ range (N/(k+1)+1), (parts k (N-(k+1)*i)).card := by
  rw [parts,card_biUnion]
  · exact sum_congr rfl fun i _ => card_image_of_injective _ (fun a b h =>
      List.map_injective_iff.mpr (add_left_injective i) (List.cons.inj h).2)
  intro i _ j _ hij
  refine disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨ys,_,rfl⟩ := mem_image.mp hx
  obtain ⟨zs,_,he⟩ := mem_image.mp hx'
  exact hij (List.cons.inj he).1.symm


private theorem tiled {d : ℕ} (hd : 0 < d) (N : ℕ) (f : ℕ → ℕ) :
    d * (∑ i ∈ range (N/d+1), f (N-d*i)) =
      ∑ v ∈ range (d*(N/d+1)), f (N-d*(v/d)) := by
  have h (r : ℕ) : (∑ v ∈ range (d*r), f (N-d*(v/d))) =
      d * (∑ i ∈ range r, f (N-d*i)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ,mul_add]
      congr 1
      have he : (∑ v ∈ range d, f (N-d*((d*r+v)/d))) =
          ∑ _v ∈ range d, f (N-d*r) := by
        apply sum_congr rfl
        intro v hv
        rw [add_comm,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt (mem_range.mp hv),zero_add]
      simp [he]
  exact (h _).symm

private theorem simplex (k N : ℕ) :
    (N+(k+1)).choose (k+1) = ∑ i ∈ range (N+1), (N-i+k).choose k := by
  rw [← add_assoc,← Nat.sum_range_add_choose,← sum_range_reflect (fun i => (i+k).choose k)]
  simp

theorem parts_lower (k N : ℕ) : (N+k).choose k ≤ k.factorial * (parts k N).card := by
  induction k generalizing N with
  | zero => simp [parts]
  | succ k ih =>
    rw [simplex,Nat.factorial_succ,parts_step,mul_assoc,mul_sum,
      tiled (Nat.succ_pos k) N (fun i => k.factorial * (parts k i).card)]
    have hb : N+1 ≤ (k+1)*(N/(k+1)+1) := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp (Nat.lt_succ_self _)
    apply le_trans (sum_le_sum_of_subset (f := fun i => (N-i+k).choose k) (range_mono hb))
    apply sum_le_sum
    intro i _
    exact le_trans (Nat.choose_le_choose _ (Nat.add_le_add_right
      (Nat.sub_le_sub_left (Nat.mul_div_le i (k+1)) N) k)) (ih _)

theorem parts_upper (k N : ℕ) :
    k.factorial * (parts k N).card ≤ (N+k^2+k).choose k := by
  induction k generalizing N with
  | zero => simp [parts]
  | succ k ih =>
    rw [Nat.factorial_succ,parts_step,mul_assoc,mul_sum,
      tiled (Nat.succ_pos k) N (fun i => k.factorial * (parts k i).card),simplex]
    have hd : (k+1)*(N/(k+1)+1) ≤ N+k+1 := by
      rw [mul_add,mul_one]
      have := Nat.mul_div_le N (k+1)
      omega
    have hk : k^2 + k ≤ (k+1)^2 := by rw [add_sq]; omega
    refine le_trans ?_ (sum_le_sum_of_subset (range_mono (show (k+1)*(N/(k+1)+1) ≤
      N+(k+1)^2+1 by omega)))
    apply sum_le_sum
    intro i hi
    refine (ih _).trans (Nat.choose_le_choose k (Nat.add_le_add_right ?_ k))
    have hi' := (mem_range.mp hi).trans_le hd
    have ht := Nat.mod_add_div i (k+1)
    have hr := Nat.mod_lt i (show 0 < k+1 by omega)
    simp only [Nat.succ_eq_add_one]
    omega

end NumberTheory.Counting.SelfPowers
