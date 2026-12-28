import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialBlock
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_five_base

Topic: combinatorics   Node: ceff3c51cddd

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Section 4.3 gives another 29-point example. The integer coefficients and equally spaced parameters here are from experiment 86424.

Five polynomials of degree below five realize a block of length 29 with a first-parameter insertion site.
-/

set_option maxHeartbeats 1600000

/-- Five polynomials of degree below five realize a block of length 29 with a first-parameter insertion site. -/
theorem alternating_tverberg_five_base :
    alternating_tverberg_polynomial_block 5 5 29 := by
  let c : Fin 5 → Fin 5 → ℤ :=
    ![![-68828499,117381991,-57357148,10671100,-666944],
      ![22282480772,-23209666994,8123383402,-1160483348,58024168],
      ![1121667070,-1037765340,349478746,-50687752,2667776],
      ![865560500,-1512630000,804335000,-168070000,12005000],
      ![-24200879843,25642680343,-9219840000,1368570000,-72030000]]
  let x : Fin 29 → ℤ := ![1,1,1,1,2,2,2,3,3,3,3,4,4,4,4,5,5,5,6,6,6,6,7,7,7,7,8,8,8]
  have hz : ∀ j, ∑ i, c i j = 0 := by decide +kernel
  have ht : ∀ (j : Fin 29) (i : Fin 5), j.val%5=i.val ∨ (j.val=0 ∧ i.val+1<5) →
      0 < ∑ a : Fin 5, c i a * (x j)^a.val := by decide +kernel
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
