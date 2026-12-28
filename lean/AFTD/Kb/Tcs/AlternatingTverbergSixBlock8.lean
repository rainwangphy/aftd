import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialBlock
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# alternating_tverberg_six_block_8

Topic: combinatorics   Node: 04035c643602

Provenance: helper lemma. OP-4489, experiment 86470. Integer polynomial certificates found using alternating_block_separator for the insertion argument.

Six polynomials of degree below 8 realize a block of length 60 with a first-parameter insertion site.
-/

set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

/-- Six polynomials of degree below 8 realize a block of length 60 with a first-parameter insertion site. -/
theorem alternating_tverberg_six_block_8 :
    alternating_tverberg_polynomial_block 6 8 60 := by
  let c : Fin 6 → Fin 8 → ℤ :=
    ![![6586355710470,-15034436812390,12574357196048,-5038230730508,1053559011376,-116532982096,6442929280,-140063680],
      ![13023065117644593,-17199324217349949,8867155318079796,-2361212291728532,355526743943392,-30556327838592,1397532729280,-26373052288],
      ![17532450184282364,-24050979491097822,12995036984716328,-3640618732440588,576532253380176,-51960881577536,2481278053088,-48652510848],
      ![3199560334221558,-3923152035879496,1830499746531702,-433397734370608,57509016167064,-4343766118288,174799441600,-2913324032],
      ![1335937099648,-2213325087302,1122242561374,-233535613396,20460548960,-362297792,-44820512,1867520],
      ![-33762997928958633,45190703506226959,-23706388649085248,6440500524883632,-990642033050968,86977870814304,-4060008332736,78077083328]]
  let x : Fin 60 → ℤ := ![1,1,1,1,1,2,2,2,2,2,3,3,3,4,4,4,4,4,5,5,5,5,6,6,6,6,7,7,7,7,7,8,8,8,9,9,9,9,9,10,10,10,10,11,11,11,11,11,12,12,12,12,12,13,13,13,13,13,14,14]
  have hz : ∀ j, ∑ i, c i j = 0 := by decide +kernel
  have ht : ∀ (j : Fin 60) (i : Fin 6), j.val%6=i.val ∨ (j.val=0 ∧ i.val+1<6) →
      0 < ∑ a : Fin 8, c i a * (x j)^a.val := by decide +kernel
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
