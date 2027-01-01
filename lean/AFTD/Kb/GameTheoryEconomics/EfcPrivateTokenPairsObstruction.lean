import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# efc_private_token_pairs_obstruction

Topic: fair_division   Node: 2ec967ea257d

Provenance: original. Related work: OP-4563, IN-3550, related to arXiv:2610.14994. Experiment 94036. Counterexample to certifying a marker by private token pairs with nonnegative incident scores.

There is an integer score for each vector of three natural counts and each of three rows. Every score is minus three, zero or one. A row whose corresponding count is positive has nonnegative score. For every three-by-three natural matrix P whose row and column sums are all two, regard its rows as three count vectors. There is a permutation π from agents to vectors such that vector π(0) has zero count at index zero and the total score of agents 1 and 2 on their assigned vectors strictly exceeds the total of all three agents under every permutation of the vectors.
-/

set_option maxHeartbeats 600000
namespace PairTokens
open Finset

def score (x : Fin 3 → ℕ) : Fin 3 → ℤ :=
  ![if x 0 = 0 then -3 else 0,
    if x 0 ≠ 0 ∧ x 2 ≠ 0 then 1 else if x 1 = 0 then -3 else 0,
    if x 0 ≠ 0 ∧ x 2 = 0 then 1 else if x 2 = 0 then -3 else 0]

lemma reserve (x : Fin 3 → ℕ) (i : Fin 3) (h : 0 < x i) : 0 ≤ score x i := by
  fin_cases i <;> simp [score] at h ⊢ <;> split_ifs <;> omega

lemma exchange (x y z : Fin 3 → ℕ) (sx : x 0 + x 1 + x 2 = 2)
    (sy : y 0 + y 1 + y 2 = 2) (s₀ : x 0 + y 0 + z 0 = 2)
    (s₂ : x 2 + y 2 + z 2 = 2) (hx : x 0 ≠ 0) :
    score y 1 < score x 1 ∨ score z 2 < score x 2 := by
  by_cases x₂ : x 2 = 0
  · by_cases zz : z 0 ≠ 0 ∧ z 2 = 0
    · have x₁ : x 1 ≠ 0 := by omega
      have y₀ : y 0 = 0 := by omega
      have y₁ : y 1 = 0 := by omega
      left
      norm_num [score,x₂,x₁,y₀,y₁]
    · right
      simp [score,hx,x₂,zz] <;> split_ifs <;> omega
  · by_cases yy : y 0 ≠ 0 ∧ y 2 ≠ 0
    · have z₀ : z 0 = 0 := by omega
      have z₂ : z 2 = 0 := by omega
      right
      norm_num [score,x₂,z₀,z₂]
      exact (by decide : (-3:ℤ)<0)
    · left
      simp [score,hx,x₂,yy] <;> split_ifs <;> omega

lemma improve (P : Fin 3 → Fin 3 → ℕ) (pairs : ∀ j, ∑ i, P j i = 2)
    (supply : ∀ i, ∑ j, P j i = 2) (σ : Equiv.Perm (Fin 3)) :
    ∃ π : Equiv.Perm (Fin 3), (∑ i, score (P (σ i)) i) <
      ∑ i ∈ univ.erase (0 : Fin 3), score (P (π i)) i := by
  have total (i : Fin 3) : P (σ 0) i + P (σ 1) i + P (σ 2) i = 2 := by
    rw [← Fin.sum_univ_three (fun j => P (σ j) i),Equiv.sum_comp σ (fun j => P j i)]
    exact supply i
  have pair (i : Fin 3) : P (σ i) 0 + P (σ i) 1 + P (σ i) 2 = 2 :=
    (Fin.sum_univ_three (P (σ i))).symm.trans (pairs (σ i))
  have erase : (univ : Finset (Fin 3)).erase 0 = {1,2} := by decide
  have n₁₂ : (1 : Fin 3) ≠ 2 := by decide
  simp only [Fin.sum_univ_three,erase,sum_pair n₁₂]
  by_cases h : P (σ 0) 0 = 0
  · refine ⟨σ,?_⟩
    have neg : score (P (σ 0)) 0 = -3 := by simp [score,h]
    omega
  have zero : score (P (σ 0)) 0 = 0 := by simp [score,h]
  rcases exchange _ _ _ (pair 0) (pair 1) (total 0) (total 2) h with w|w
  · refine ⟨(Equiv.swap 0 1).trans σ,?_⟩
    simp only [Equiv.trans_apply,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide) n₁₂.symm]
    omega
  · refine ⟨(Equiv.swap 0 2).trans σ,?_⟩
    simp only [Equiv.trans_apply,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 3) ≠ 0 by decide) n₁₂]
    omega

end PairTokens

open Finset PairTokens

open Finset in
/-- There is an integer score for each vector of three natural counts and each of three rows. Every score is minus three, zero or one. A row whose corresponding count is positive has nonnegative score. For every three-by-three natural matrix P whose row and column sums are all two, regard its rows as three count vectors. There is a permutation π from agents to vectors such that vector π(0) has zero count at index zero and the total score of agents 1 and 2 on their assigned vectors strictly exceeds the total of all three agents under every permutation of the vectors. -/
theorem efc_private_token_pairs_obstruction :
    ∃ v : (Fin 3 → ℕ) → Fin 3 → ℤ,
      (∀ x i, v x i = -3 ∨ v x i = 0 ∨ v x i = 1) ∧
      (∀ x i, 0 < x i → 0 ≤ v x i) ∧
      ∀ P : Fin 3 → Fin 3 → ℕ, (∀ j, ∑ i, P j i = 2) → (∀ i, ∑ j, P j i = 2) →
        ∃ π : Equiv.Perm (Fin 3), P (π 0) 0 = 0 ∧
          ∀ σ : Equiv.Perm (Fin 3), (∑ i, v (P (σ i)) i) <
            ∑ i ∈ univ.erase (0 : Fin 3), v (P (π i)) i := by
  classical
  refine ⟨score,?_,reserve,?_⟩
  · intro x i
    fin_cases i <;> simp [score] <;> split_ifs <;> omega
  intro P pairs supply
  obtain ⟨σ,_,best⟩ := exists_max_image univ
    (fun τ : Equiv.Perm (Fin 3) => ∑ i, score (P (τ i)) i) ⟨Equiv.refl _,mem_univ _⟩
  obtain ⟨π,gain⟩ := improve P pairs supply σ
  have strict (τ : Equiv.Perm (Fin 3)) := (best τ (mem_univ _)).trans_lt gain
  refine ⟨π,?_,strict⟩
  by_contra positive
  have lower := reserve (P (π 0)) 0 (Nat.pos_of_ne_zero positive)
  have bad := strict π
  rw [← sum_erase_add univ (fun i => score (P (π i)) i) (mem_univ 0)] at bad
  omega
