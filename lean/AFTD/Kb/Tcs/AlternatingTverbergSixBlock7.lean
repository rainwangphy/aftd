import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialBlock
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# alternating_tverberg_six_block_7

Topic: combinatorics   Node: beb5c7cf0a08

Provenance: helper lemma. OP-4489, experiment 86470. Integer polynomial certificates found using alternating_block_separator for the insertion argument.

Six polynomials of degree below 7 realize a block of length 53 with a first-parameter insertion site.
-/

set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

/-- Six polynomials of degree below 7 realize a block of length 53 with a first-parameter insertion site. -/
theorem alternating_tverberg_six_block_7 :
    alternating_tverberg_polynomial_block 6 7 53 := by
  let c : Fin 6 → Fin 7 → ℤ :=
    ![![-248777617112,459846356652,-273950685940,74000595544,-9988224144,658008000,-16872000],
      ![134962016876176,-160238511291598,70684534692532,-15218731101144,1720475320368,-98185362080,2231485504],
      ![19737347298664,-24176082178240,11128673146428,-2518342032040,299802626048,-17988157696,428289472],
      ![311489208643890,-403338026937242,199848632399336,-49307607478752,6449992409440,-427002981824,11236920576],
      ![675740034729,-1365497984054,961593776884,-320182134952,54529910912,-4561687488,147873408],
      ![-466615535236347,588658272034482,-282349483329240,67290862151344,-8514812042624,547080181088,-14027696960]]
  let x : Fin 53 → ℤ := ![1,1,1,1,1,2,2,2,2,2,3,3,3,4,4,4,4,4,5,5,5,5,5,6,6,6,6,7,7,7,7,7,8,8,8,9,9,9,9,9,10,10,10,10,10,11,11,11,11,12,12,12,12]
  have hz : ∀ j, ∑ i, c i j = 0 := by decide +kernel
  have ht : ∀ (j : Fin 53) (i : Fin 6), j.val%6=i.val ∨ (j.val=0 ∧ i.val+1<6) →
      0 < ∑ a : Fin 7, c i a * (x j)^a.val := by decide +kernel
  have hm : ∀ a b, a ≤ b → x a ≤ x b := by decide +kernel
  have hp : ∀ j, 0 < x j := by decide +kernel
  refine ⟨fun i j => (c i j:ℝ),fun j => (x j:ℝ),?_,?_,?_,?_⟩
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
