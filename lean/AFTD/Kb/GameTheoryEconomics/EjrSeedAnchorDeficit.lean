import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrSeedSixDeficit

/-!
# ejr_seed_anchor_deficit

Topic: social_choice   Node: 393cc1f609c3

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Experiment 95015, testing the rounding of dual loads for ejr_prepaid_seed_alternative. This concerns the array calculation. It leaves the unrestricted alternative open.

After three anchor and nine label purchases, the three copies of the six-subset row have total shortfall at least 3906 from three hits.
-/

open Finset

theorem ejr_seed_anchor_deficit (b : Fin 3 → ℕ) (c : Fin 18 → ℕ)
    (hb : ∑ i, b i = 3) (hc : ∑ j, c j = 9) :
    3906 ≤ ∑ i, ∑ J ∈ (univ : Finset (Fin 18)).powersetCard 6,
      (3 - b i - ∑ j ∈ J, c j) := by
  rw [sum_comm]
  calc
    3906 = 3 * 1302 := rfl
    _ ≤ 3 * ∑ J ∈ (univ : Finset (Fin 18)).powersetCard 6, (2 - ∑ j ∈ J, c j) :=
      Nat.mul_le_mul_left 3 (ejr_seed_six_deficit c hc)
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum (fun J _ => EJRSeedSix.anchors b hb (∑ j ∈ J, c j))
