import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialBlock
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_six_block_5

Topic: combinatorics   Node: e328e9f60693

Provenance: helper lemma. OP-4489, experiment 86470. Integer polynomial certificates found using alternating_block_separator for the insertion argument.

Six polynomials of degree below 5 realize a block of length 35 with a first-parameter insertion site.
-/

set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

/-- Six polynomials of degree below 5 realize a block of length 35 with a first-parameter insertion site. -/
theorem alternating_tverberg_six_block_5 :
    alternating_tverberg_polynomial_block 6 5 35 := by
  let c : Fin 6 → Fin 5 → ℤ :=
    ![
      ![-20708649, 35214723, -17207208, 3201343, -200084],
      ![300125, 0, 0, 0, 0],
      ![6684684125, -6962900000, 2437015000, -348145000, 17407250],
      ![336440149, -311329723, 104843708, -15206343, 800334],
      ![259608125, -453789000, 241300500, -50421000, 3601500],
      ![-7260323875, 7692804000, -2765952000, 410571000, -21609000]
    ]
  let x : Fin 35 → ℤ :=
    ![1,1,1,1,1, 2,2,2,2, 3,3,3,3, 4,4,4,4,4, 5,5,5,5,
      6,6,6,6,6, 7,7,7,7,7, 8,8,8]
  have hz : ∀ j, ∑ i, c i j = 0 := by decide +kernel
  have ht : ∀ (j : Fin 35) (i : Fin 6),
      j.val % 6 = i.val ∨ (j.val = 0 ∧ i.val + 1 < 6) →
      0 < ∑ a : Fin 5, c i a * (x j) ^ a.val := by decide +kernel
  have hm : ∀ a b, a ≤ b → x a ≤ x b := by decide +kernel
  have hp : ∀ j, 0 < x j := by decide +kernel
  refine ⟨fun i j => (c i j : ℝ), fun j => (x j : ℝ), ?_, ?_, ?_, ?_⟩
  · intro a b hab
    dsimp only
    exact_mod_cast hm _ _ hab
  · intro j
    dsimp only
    exact_mod_cast hp j
  · intro a
    dsimp only
    exact_mod_cast hz a
  · intro j i h
    dsimp only
    exact_mod_cast ht j i h
