import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialBlock
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# alternating_tverberg_seven_block_9

Topic: combinatorics   Node: 7958dbe41b3e

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Experiments 86509 and 91307, with the tool alternating_block_separator. The block predicate asks for real coefficients.

There exists a seven-color polynomial block of degree below nine with length 83 and a first-parameter insertion site.
-/

set_option maxHeartbeats 3900000
set_option maxHeartbeats 5000000
set_option maxRecDepth 4900

/-- There exists a seven-color polynomial block of degree below nine with length 83 and a first-parameter insertion site. -/
theorem alternating_tverberg_seven_block_9 :
    alternating_tverberg_polynomial_block 7 9 83 := by
  let c : Fin 7 → Fin 9 → ℤ :=
    ![![-77744759848491188,157709892412764604,-113105664383101664,40374531327843328,-8134236453892160,967633535326528,-67324529900864,2530468923904,-39638847488],
      ![15288889789359656,-20536064171769508,10896888657031988,-3044039274861496,496502997739520,-48922538578336,2867050147328,-91964330368,1242761216],
      ![3205823447153310715,-4387453589534264030,2388062562160820440,-688786259539710800,116709062667318400,-12012552243664640,738877211073280,-24974121088640,356773158400],
      ![316505669743351379,-455279303345587702,263537524518462452,-81361570046846944,14789291966318480,-1631875838367424,107327894258432,-3864506831872,58553133824],
      ![83512859776466486,-171352321935880948,125290133211935528,-45892247555310976,9536964732821120,-1174274574562816,84700974714368,-3300127335808,53513559296],
      ![-949994021139321,1929500749626558,-1375424293062468,482670734877816,-94235727879120,10731659741376,-708381078528,25101570048,-369140736],
      ![-3542436112592857727,4874981885825111026,-2673306019872086276,778226914354009072,-133303350182426240,13889260000105312,-865740219214016,29675149092736,-430074624512]]
  let x : Fin 83 → ℤ := ![1,1,1,1,1,1,2,2,2,2,2,3,3,3,3,4,4,4,4,4,4,5,5,5,5,5,5,6,6,6,6,7,7,7,7,7,8,8,8,8,8,8,9,9,9,9,10,10,10,10,10,10,11,11,11,11,11,11,12,12,12,12,13,13,13,13,13,13,14,14,14,14,15,15,15,15,15,15,16,16,16,16,16]
  have hz : ∀ j, ∑ i, c i j = 0 := by decide +kernel
  have ht : ∀ (j : Fin 83) (i : Fin 7), j.val%7=i.val ∨ (j.val=0 ∧ i.val+1<7) →
      0 < ∑ a : Fin 9, c i a * (x j)^a.val := by decide +kernel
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
