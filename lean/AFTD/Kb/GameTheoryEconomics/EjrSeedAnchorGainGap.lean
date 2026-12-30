import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrSeedAnchorCharge
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_seed_anchor_gain_gap

Topic: social_choice   Node: 9ad8f39524eb

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Experiment 95015, testing the rounding of dual loads for ejr_prepaid_seed_alternative. This concerns the array calculation. It leaves the unrestricted alternative open.

With the four-copy anchor capacities, buying any subset of anchors alone cannot earn 4642 units of surplus. This upper bound applies at all price scales, with g the gross balance before subtracting the seed and population charge.
-/

open Finset

theorem ejr_seed_anchor_gain_gap
    (b : Fin 4 → Fin 3 → ℕ) (hb : ∀ r i, b r i ≤ 1)
    (K : ℕ) (pos : 0 < K) (A : Fin 4 → ℕ) (V : Fin 4 → Fin 18 → ℕ)
    (p : Fin 4 → Fin 3 → Finset (Fin 18) → ℕ) (g : Fin 4 → ℕ)
    (anchor : ∀ r i, b r i = 0 →
        18568*K ≤ A r + ∑ J ∈ (univ : Finset (Fin 18)).powersetCard 6, p r i J)
    (moves : ∀ r j, 18568*K ≤ V r j + ∑ i, ∑ J ∈ (univ : Finset (Fin 18)).powersetCard 6,
        if j ∈ J then p r i J else 0)
    (cap : ∀ r, 2*g r + 2*(3 - ∑ i, b r i)*A r + (∑ j, V r j) +
        2*(∑ i, (4-b r i)*(∑ J ∈ (univ : Finset (Fin 18)).powersetCard 6, p r i J)) ≤
        2*K*(4*(3*18564)+5*(4*4646))) :
    (∑ r, g r) < K * (4*(3*18564+2*(4*4646)) + 18568*(∑ r, ∑ i, b r i) + 4642) := by
  have lower (r : Fin 4) (_ : r ∈ univ) :
      g r ≤ K*(3*18564+2*(4*4646)+12) + (18568*K)*(∑ i, b r i) := by
    have z := ejr_seed_anchor_charge (b r) (hb r) (18568*K) (A r) (V r) (p r) (anchor r) (moves r)
    have le := sum_le_sum (s := univ) fun i _ => hb r i
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at le
    have eq : 12 - (∑ i, b r i) + (∑ i, b r i) = 12 := by omega
    linarith only [cap r,z,congrArg (fun x => x*K) eq]
  have z := sum_le_sum lower
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum] at z
  linarith only [pos,z]
