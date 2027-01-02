import AFTD.Prelude

/-!
# kneser_overlap_clique_cycle

Topic: combinatorics   Node: 42124002be83

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

Three explicit ten-sets of 22 points have exactly one majority hit at either end, two red conflicts and one partner conflict. On the resulting cycle of five binary labels, pairwise constraints give a total at most two. The value one half at each vertex exceeds that bound.
-/

open Finset in
theorem kneser_overlap_clique_cycle :
    let P : Finset ℕ := {0,1,5,6,7,8,9,17,18,19}
    let Q : Finset ℕ := {2,3,4,10,11,12,13,17,18,19}
    let R : Finset ℕ := {0,1,5,6,7,8,9,14,15,21}
    let C (A : Finset ℕ) (j : ℕ) := (A ∩ range j).card
    let one (A : Finset ℕ) := A ⊆ range 22 ∧ A.card = 10 ∧
      (if 0 ∈ A then 1 else 0) + (if 3 ≤ C A 5 then 1 else 0) = 1 ∧
      (if 21 ∈ A then 1 else 0) + (if C A 17 ≤ 7 then 1 else 0) = 1
    (one P ∧ one Q ∧ one R ∧ ∀ j ∈ range 23, C P j + C Q j ≤ j ∧
      C Q j + C R j ≤ j ∧ j ≤ C P j + C R j + 2) ∧
    ∀ a b c x z : ℕ, a+b ≤ 1 → b+c ≤ 1 → a+x ≤ 1 → c+z ≤ 1 → x+z ≤ 1 →
      a+b+c+x+z ≤ 2 := by
  intro P Q R C one
  constructor
  · dsimp only [one,C,P,Q,R]
    decide +kernel
  · intros
    omega
