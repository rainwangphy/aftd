import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaMonotoneRankSubsetBound

/-!
# borda_two_rank_sums_obstruction

Topic: social_choice   Node: cefd11a73a47

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1. For the general feasibility problem see arXiv:1909.04650 §5.3, arXiv:1909.02155 Theorem 1.7 and Problem 8.4, https://arxiv.org/pdf/1909.02155#page=3. Only the consecutive weights 0 to n−1 are used here. Uniform sharpness of borda_capacity_criterion. The first six ranks give the basic two-permutation obstruction.

For each n at least six take capacities 3 on indices 0 through 2, 7 on indices 3 through 5 and twice the index thereafter. Their total is twice the sum of ranks and every subset of size m has sum at least m times m minus one, in the sense m(m−1). No two rank permutations have coordinatewise sum at most these capacities.
-/

namespace BordaTwo
open Finset

private def twoBallotCapacity (i : ℕ) : ℕ := if i < 3 then 3 else if i < 6 then 7 else 2*i

private lemma twoBallotCost (m : ℕ) : m*(m-1) ≤ ∑ j ∈ range m, twoBallotCapacity j ∧
    (6 ≤ m → (∑ j ∈ range m, twoBallotCapacity j) = m*(m-1)) := by
  by_cases h : m < 6
  · interval_cases m <;> decide
  have hm : 6 ≤ m := by omega
  clear h
  suffices (∑ j ∈ range m, twoBallotCapacity j) = m*(m-1) from ⟨this.ge,fun _ => this⟩
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [sum_range_succ,ih,show twoBallotCapacity m = 2*m by unfold twoBallotCapacity; split_ifs <;> omega]
    rw [Nat.add_sub_cancel, Nat.mul_sub_left_distrib, Nat.mul_one]
    have : m ≤ m*m := Nat.le_mul_of_pos_right m (by omega)
    rw [Nat.add_mul,one_mul]
    omega

private def twoBallotPrice (a : ℕ) : ℕ :=
  2*a + if a%4=0 then 2 else if a%4=3 then 0 else 1

private lemma monoPrice : Monotone twoBallotPrice := by
  intro a b le
  rcases le.eq_or_lt with rfl|h
  · exact le_rfl
  unfold twoBallotPrice
  split_ifs <;> omega

private lemma pricePair {x y s : ℕ} (p : x+y ≤ s) (r : s = 3 ∨ s = 7) :
    twoBallotPrice x + twoBallotPrice y ≤ 2*s + 2 := by
  unfold twoBallotPrice
  split_ifs <;> omega

end BordaTwo
open BordaTwo Finset

theorem borda_two_rank_sums_obstruction (n : ℕ) (hn : 6 ≤ n) :
    ∃ C : Fin n → ℕ, (∀ i, C i = if i.val < 3 then 3 else if i.val < 6 then 7 else 2*i.val) ∧
      (∑ i, C i) = 2 * (∑ i : Fin n, i.val) ∧
      (∀ A : Finset (Fin n), 2 * A.card * (A.card-1) ≤ 2 * (∑ i ∈ A, C i)) ∧
      ¬ ∃ P : Fin 2 → Equiv.Perm (Fin n), ∀ i, (∑ v, (P v i).val) ≤ C i := by
  let C (i : Fin n) := twoBallotCapacity i.val
  refine ⟨C,fun _ => rfl,?_,?_,?_⟩
  · change (∑ i : Fin n, twoBallotCapacity i.val) = _
    rw [Fin.sum_univ_eq_sum_range twoBallotCapacity,Fin.sum_univ_eq_sum_range (fun j => j), (twoBallotCost n).2 hn,
      mul_comm 2,sum_range_id_mul_two]
  · intro A
    have h := borda_monotone_rank_subset_bound n A Fin.val Fin.val_injective.injOn twoBallotCapacity
      (by intro a b ab; unfold twoBallotCapacity; split_ifs <;> omega)
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ((twoBallotCost A.card).1.trans h)
  · rintro ⟨P,hP⟩
    let j (i : Fin 6) : Fin n := ⟨i.val,by omega⟩
    have inj : Function.Injective j := by
      intro a b e
      exact Fin.ext (congrArg (@Fin.val n) e)
    have low (v : Fin 2) : 37 ≤ ∑ i, twoBallotPrice (P v (j i)).val := by
      have b := borda_monotone_rank_subset_bound 6 univ (fun i => (P v (j i)).val)
        (fun _ _ _ _ h => inj ((P v).injective (Fin.ext h))) twoBallotPrice monoPrice
      rw [card_fin] at b
      exact le_trans (by decide) b
    have high (i : Fin 6) : twoBallotPrice (P 0 (j i)).val + twoBallotPrice (P 1 (j i)).val ≤ 2*twoBallotCapacity i.val+2 := by
      have e := hP (j i)
      rw [Fin.sum_univ_two] at e
      exact pricePair e (by change twoBallotCapacity i.val = 3 ∨ twoBallotCapacity i.val = 7; unfold twoBallotCapacity; split_ifs <;> omega)
    have sum := sum_le_sum (s:=univ) (fun i _ => high i)
    rw [sum_add_distrib,show (∑ i : Fin 6, (2*twoBallotCapacity i.val+2)) = 72 by decide] at sum
    have := low 0
    have := low 1
    omega
