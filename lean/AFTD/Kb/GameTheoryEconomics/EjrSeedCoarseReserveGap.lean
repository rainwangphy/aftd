import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_seed_coarse_reserve_gap

Topic: social_choice   Node: 9dd56afcca57

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Arithmetic test on the two-row examples with 0 or 90 private voters from experiments 95066 and 95068. The strengthened repair bound succeeds in 95073.

A reserve cover on two rows and three seed columns may charge at least 369 scaled units per surviving demand even though its private voters cannot overflow. Under the necessary inequalities for the two coarse tests this is impossible for all disjoint choices of full and partial marks and every positive scale.
-/

theorem ejr_seed_coarse_reserve_gap
    (N d f p w Z A B : ℕ) (pos : 0 < N)
    (row : f+p ≤ 2) (variant : d=0 ∨ d=90)
    (income : w+4*f*N ≤ (202+2*d)*p*N + (if f=2 then 4*N else 0))
    (cost : 2*A+2*B+3*Z ≤ w)
    (first : f < 2 → 369*N ≤ A+Z)
    (second : f = 0 → 369*N ≤ B+Z) :
    False := by
  have u : (202+2*d)*p*N ≤ 382*p*N := by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  by_cases both : f=2
  · subst f
    rw [show p=0 by omega] at income
    simp at income
    omega
  rw [if_neg both] at income
  have lv := first (by omega)
  have eq := Nat.mul_le_mul_right N row
  by_cases none : f=0
  · have rv := second none
    rw [none] at income eq
    linarith only [pos,cost,income,u,lv,rv,eq,Nat.zero_le A]
  rw [show f=1 by omega] at income eq
  linarith only [pos,cost,income,u,lv,eq,Nat.zero_le B,Nat.zero_le Z]
