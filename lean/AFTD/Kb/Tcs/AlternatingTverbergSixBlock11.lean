import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialBlock
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# alternating_tverberg_six_block_11

Topic: combinatorics   Node: 07779033e57a

Provenance: helper lemma. OP-4489, experiment 86470. Integer polynomial certificates found using alternating_block_separator for the insertion argument.

Six polynomials of degree below 11 realize a block of length 80 with a first-parameter insertion site.
-/

set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

/-- Six polynomials of degree below 11 realize a block of length 80 with a first-parameter insertion site. -/
theorem alternating_tverberg_six_block_11 :
    alternating_tverberg_polynomial_block 6 11 80 := by
  let c : Fin 6 → Fin 11 → ℤ :=
    ![![2015993900449000,0,0,0,0,0,0,0,0,0,0],
      ![-125879889923239828507,269898475012455332546,-213178301006437096800,87606167799722275696,-21473466170970650896,3348280825411441824,-340935709205111296,22601338811654912,-940247553431552,22288530123264,-229618160640],
      ![-44247589101478145710,106984574840295560558,-98681253000887878208,47082891980820524264,-13219366685541453952,2328899772232120960,-264655403893151360,19373000693155072,-881851809256192,22695642782208,-252173808640],
      ![596597632716714707801,-917564382641005196464,585255264465990816948,-207002611168740947912,45415625038240746560,-6505115493077842048,619504863326581184,-38907805735713792,1548047575392256,-35347147010560,352686374912],
      ![136767132316826715679,-297667758869391168486,240750684025350250512,-101935545157756772816,25859986619499370000,-4186694027585204800,443544606832975808,-30626714230891648,1327649139576576,-32790605813760,351815312384],
      ![-563239302002723898263,838349091657645471846,-514146394484016092452,174249096545954920768,-36582778801228011712,5014628923019484064,-457458357061294336,27560180461795456,-1053597352281088,23153579918848,-222709718016]]
  let x : Fin 80 → ℤ := ![1,1,1,1,1,2,2,2,2,2,3,3,3,3,4,4,4,4,4,5,5,5,5,6,6,6,6,7,7,7,7,7,8,8,8,8,8,9,9,9,10,10,10,10,10,11,11,11,11,11,12,12,12,13,13,13,13,13,14,14,14,14,14,15,15,15,15,16,16,16,17,17,17,17,17,18,18,18,18,18]
  have hz : ∀ j, ∑ i, c i j = 0 := by decide +kernel
  have ht : ∀ (j : Fin 80) (i : Fin 6), j.val%6=i.val ∨ (j.val=0 ∧ i.val+1<6) →
      0 < ∑ a : Fin 11, c i a * (x j)^a.val := by decide +kernel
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
