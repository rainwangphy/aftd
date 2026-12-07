import AFTD.Prelude

/-!
# water_filling_reserve_uniform_mixture

Topic: approximation   Node: 9867699e25f3

Provenance: helper lemma. Intermediate lemma for OP-2336 and the water-filling relaxation of arXiv:2611.30731, Sections 2–3.

The absolute improvement in squared load at an almost tight prefix implies a uniform improvement in the ratio after mixing the two assignments.
-/

open Finset
open scoped BigOperators Pointwise

theorem water_filling_reserve_uniform_mixture (Q g A E : ℝ)
    (hpos : 0 < Q+g) (hA : Q+A ≤ (1+Real.sqrt 2)/2*(Q+g))
    (hE : Q+E ≤ 3*(Q+g))
    (hsharp : ((1+Real.sqrt 2)/2-1/10^20)*(Q+g) < Q+A →
        Q+g ≤ 110 ∧ E+3/10 ≤ A) :
    Q+(1-1/10^21)*A+(1/10^21)*E ≤ ((1+Real.sqrt 2)/2-1/10^24)*(Q+g) := by
  let r := (1+Real.sqrt 2)/2
  have h0 : 0 ≤ r := by dsimp [r]; positivity
  change Q+A ≤ r*(Q+g) at hA
  change (r-1/10^20)*(Q+g)<Q+A → _ at hsharp
  change _ ≤ (r-1/10^24)*(Q+g)
  rcases le_or_gt (Q+A) ((r-1/10^20)*(Q+g)) with hfar | hnear
  · nlinarith only [hfar, hE, hpos, mul_nonneg h0 hpos.le]
  · obtain ⟨hc,hg⟩ := hsharp hnear
    nlinarith only [hc,hg,hA]
