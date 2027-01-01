import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairDeleteMinimum
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rank_pair_singleton_obstruction

Topic: social_choice   Node: 3227b4b5bd0a

Provenance: helper lemma. IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Counterexample to the proposed extension with singleton ranks, experiment 100869.

There is no pairing of ranks 0 through 20 with one copy on 0 through 2 and 6 through 12, and two elsewhere, giving the targets 12 through 20 and 27 through 33. The list is strictly increasing, has the correct mass and total, and satisfies all shortfall inequalities. Every singleton rank is at most the first target.
-/

open Finset RankPeel
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace RankPeel

def testSum (i : Fin 16) : ℕ := if i.val < 9 then 12+i.val else 18+i.val

def stock (r : ℕ) : ℕ := if r < 3 ∨ 6 ≤ r ∧ r ≤ 12 then 1 else 2

def cost (r : ℕ) : ℕ := if r < 6 then 2 else if r = 6 then 1 else 0

private lemma testCuts : ∀ u, (∑ i, (2*u - testSum i)) ≤ ∑ r ∈ Icc 0 20, stock r * (u-r) := by
  intro u
  by_cases h : u ≤ 20
  · have a : ∀ v : Fin 21, (∑ i, (2*v.val - testSum i)) ≤
        ∑ r ∈ Icc 0 20, stock r * (v.val-r) := by decide +kernel
    exact a ⟨u,by omega⟩
  have b : (∑ i, (2*u - testSum i)) + (∑ i, testSum i) = 16*(2*u) := by
    rw [← sum_add_distrib]
    trans ∑ _i : Fin 16, 2*u
    · refine sum_congr rfl (fun i _ => ?_)
      unfold testSum; split <;> omega
    simp
  have d : (∑ r ∈ Icc 0 20, stock r * (u-r)) + (∑ r ∈ Icc 0 20, stock r * r) =
      (∑ r ∈ Icc 0 20, stock r) * u := by
    rw [← sum_add_distrib,sum_mul]
    refine sum_congr rfl (fun r hr => ?_)
    have lr := (mem_Icc.mp hr).2
    rw [← mul_add,Nat.sub_add_cancel (by omega)]
  rw [show (∑ i, testSum i) = 354 by decide +kernel] at b
  rw [show (∑ r ∈ Icc 0 20, stock r * r) = 354 by decide +kernel,
    show (∑ r ∈ Icc 0 20, stock r) = 32 by decide +kernel] at d
  omega

end RankPeel

open RankPeel Finset
set_option maxHeartbeats 1600000

theorem rank_pair_singleton_obstruction :
    Valid 0 20 testSum stock ∧ ¬ Fits 0 20 testSum stock := by
  constructor
  · refine ⟨?_,?_,by decide +kernel,by decide +kernel,RankPeel.testCuts,?_⟩
    · intro i j h
      unfold testSum
      split_ifs <;> omega
    · intro r _
      unfold stock; split <;> omega
    · intro r _ hr i
      unfold testSum
      unfold stock at hr
      split_ifs at * <;> omega
  rintro ⟨A,B,row,inventory⟩
  have z := inventory (fun r => if 20 < r then 1 else 0)
  rw [show (∑ r ∈ Icc 0 20, stock r * (if 20 < r then 1 else 0)) = 0 by decide +kernel] at z
  have bound (i : Fin 16) : A i ≤ 20 ∧ B i ≤ 20 := by
    have t := (sum_eq_zero_iff.mp z) i (mem_univ i)
    split_ifs at t <;> omega
  have p : (∑ i, (cost (A i) + cost (B i))) ≤
      ∑ i : Fin 16, if i.val < 9 then 2 else 0 := by
    refine sum_le_sum (fun i _ => ?_)
    have h := row i
    have := bound i
    unfold testSum at h
    unfold cost
    split_ifs at * <;> omega
  rw [inventory,show (∑ r ∈ Icc 0 20, stock r * cost r) = 19 by decide +kernel,
    show (∑ i : Fin 16, if i.val < 9 then 2 else 0) = 18 by decide +kernel] at p
  omega
