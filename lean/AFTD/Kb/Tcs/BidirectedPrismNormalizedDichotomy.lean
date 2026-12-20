import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedSignedCanonical
import AFTD.Kb.Tcs.BidirectedPrismSrc
import AFTD.Kb.Tcs.BidirectedPrismTgt
import AFTD.Kb.Tcs.BidirectedHasNzIntegerFlow
import AFTD.Kb.Tcs.BidirectedHasZeroMeanCongruentSixFlows
import AFTD.Kb.Tcs.BidirectedIncidence
import AFTD.Kb.Tcs.BidirectedK4NormalizedDichotomy

/-!
# bidirected_prism_normalized_dichotomy

Topic: graphs   Node: 437e068c226d

Provenance: helper lemma. step towards signed_cubic_zero_mean_congruent_six_flows_of_card_lt_eight

For every signing of the canonical triangular prism whose five spanning-tree edges 0,1,3,4,6 are positive, either a family of zero-mean congruent six-flows exists, or no nowhere-zero integer flow exists.
-/

set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

/-- Prism dichotomy after switching normalization: witness or no flow at all. -/
theorem bidirected_prism_normalized_dichotomy (s : Fin 9 → ℤ)
    (hs : ∀ e, s e = 1 ∨ s e = -1)
    (h0 : s 0 = 1) (h1 : s 1 = 1) (h3 : s 3 = 1) (h4 : s 4 = 1) (h6 : s 6 = 1) :
    bidirected_has_zero_mean_congruent_six_flows
        (bidirected_signed_canonical bidirected_prism_src bidirected_prism_tgt s hs) ∨
      ¬ bidirected_has_nz_integer_flow
        (bidirected_signed_canonical bidirected_prism_src bidirected_prism_tgt s hs) := by
  obtain h2|h2 := hs 2 <;>
    obtain h5|h5 := hs 5 <;>
    obtain h7|h7 := hs 7 <;>
    obtain h8|h8 := hs 8
  all_goals
    have es : s = ![s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7, s 8] := by funext i; fin_cases i <;> rfl
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8] at es
    subst s
  · left
    exact TinySix.cert (bidirected_signed_canonical bidirected_prism_src bidirected_prism_tgt ![1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide)) ![![-5, 1, 4, -5, 1, 4, 1, 4, -5], ![1, 1, -2, 1, 1, -2, 1, -2, 1], ![1, 1, -2, 1, 1, -2, 1, -2, 1], ![1, 1, -2, 1, 1, -2, 1, -2, 1], ![1, 1, -2, 1, 1, -2, 1, -2, 1], ![1, -5, 4, 1, -5, 4, -5, 4, 1]] (by decide +kernel)
  · left
    exact TinySix.cert (bidirected_signed_canonical bidirected_prism_src bidirected_prism_tgt ![1, 1, 1, 1, 1, 1, 1, 1, -1] (by decide)) ![![-5, 1, 3, -1, -3, -1, 2, 4, -4], ![1, 1, -3, -1, 3, -1, 2, -2, 2], ![1, 1, -3, -1, 3, -1, 2, -2, 2], ![1, 1, -3, -1, 3, -1, 2, -2, 2], ![1, -5, 3, -1, -3, 5, -4, 4, 2], ![1, 1, 3, 5, -3, -1, -4, -2, -4]] (by decide +kernel)
  · left
    exact TinySix.cert (bidirected_signed_canonical bidirected_prism_src bidirected_prism_tgt ![1, 1, 1, 1, 1, 1, 1, -1, 1] (by decide)) ![![-5, 1, 3, -1, 5, -1, 2, 4, -4], ![1, 1, -3, -1, -1, -1, 2, -2, 2], ![1, 1, -3, -1, -1, -1, 2, -2, 2], ![1, 1, -3, -1, -1, -1, 2, -2, 2], ![1, 1, 3, -1, -1, 5, -4, -2, -4], ![1, -5, 3, 5, -1, -1, -4, 4, 2]] (by decide +kernel)
  · left
    exact TinySix.cert (bidirected_signed_canonical bidirected_prism_src bidirected_prism_tgt ![1, 1, 1, 1, 1, 1, 1, -1, -1] (by decide)) ![![-3, 1, 1, 1, 1, -3, 2, 2, -2], ![-3, 1, 1, 1, 1, -3, 2, 2, -2], ![-3, 1, 1, 1, 1, -3, 2, 2, -2], ![3, 1, -5, -5, 1, 3, 2, -4, 4], ![3, 1, 1, 1, -5, 3, -4, -4, -2], ![3, -5, 1, 1, 1, 3, -4, 2, 4]] (by decide +kernel)
  · right
    exact TinySix.ban (bidirected_signed_canonical bidirected_prism_src bidirected_prism_tgt ![1, 1, 1, 1, 1, -1, 1, 1, 1] (by decide)) ![1, -1, 1, -1, 1, -1] 2 (by decide +kernel)
  · right
    exact TinySix.ban (bidirected_signed_canonical bidirected_prism_src bidirected_prism_tgt ![1, 1, 1, 1, 1, -1, 1, 1, -1] (by decide)) ![-1, 1, 1, 1, -1, 1] 1 (by decide +kernel)
  · left
    exact TinySix.cert (bidirected_signed_canonical bidirected_prism_src bidirected_prism_tgt ![1, 1, 1, 1, 1, -1, 1, -1, 1] (by decide)) ![![-3, 1, 2, 1, 1, 2, 1, 2, -3], ![-3, 1, 2, 1, 1, 2, 1, 2, -3], ![-3, 1, 2, 1, 1, 2, 1, 2, -3], ![3, 1, -4, -5, 1, -4, 1, -4, 3], ![3, 1, -4, 1, -5, 2, 1, -4, 3], ![3, -5, 2, 1, 1, -4, -5, 2, 3]] (by decide +kernel)
  · right
    exact TinySix.ban (bidirected_signed_canonical bidirected_prism_src bidirected_prism_tgt ![1, 1, 1, 1, 1, -1, 1, -1, -1] (by decide)) ![1, 1, -1, -1, 1, -1] 0 (by decide +kernel)
  · right
    exact TinySix.ban (bidirected_signed_canonical bidirected_prism_src bidirected_prism_tgt ![1, 1, -1, 1, 1, 1, 1, 1, 1] (by decide)) ![-1, 1, -1, 1, -1, 1] 5 (by decide +kernel)
  · right
    exact TinySix.ban (bidirected_signed_canonical bidirected_prism_src bidirected_prism_tgt ![1, 1, -1, 1, 1, 1, 1, 1, -1] (by decide)) ![1, -1, 1, -1, 1, 1] 4 (by decide +kernel)
  · left
    exact TinySix.cert (bidirected_signed_canonical bidirected_prism_src bidirected_prism_tgt ![1, 1, -1, 1, 1, 1, 1, -1, 1] (by decide)) ![![-4, 5, -1, -4, 3, 1, 3, -1, -4], ![-4, -1, -1, 2, 3, -5, 3, 5, 2], ![2, -1, 5, -4, 3, 1, 3, -1, -4], ![2, -1, -1, 2, -3, 1, -3, -1, 2], ![2, -1, -1, 2, -3, 1, -3, -1, 2], ![2, -1, -1, 2, -3, 1, -3, -1, 2]] (by decide +kernel)
  · right
    exact TinySix.ban (bidirected_signed_canonical bidirected_prism_src bidirected_prism_tgt ![1, 1, -1, 1, 1, 1, 1, -1, -1] (by decide)) ![-1, 1, -1, 1, 1, -1] 3 (by decide +kernel)
  · left
    exact TinySix.cert (bidirected_signed_canonical bidirected_prism_src bidirected_prism_tgt ![1, 1, -1, 1, 1, -1, 1, 1, 1] (by decide)) ![![-5, 2, -1, -2, -1, 2, 4, 3, -1], ![1, -4, 5, -2, -1, 2, 4, 3, -1], ![1, 2, -1, -2, 5, -4, -2, -3, -1], ![1, 2, -1, 4, -1, 2, -2, -3, -1], ![1, 2, -1, 4, -1, 2, -2, -3, -1], ![1, -4, -1, -2, -1, -4, -2, 3, 5]] (by decide +kernel)
  · right
    exact TinySix.ban (bidirected_signed_canonical bidirected_prism_src bidirected_prism_tgt ![1, 1, -1, 1, 1, -1, 1, 1, -1] (by decide)) ![1, -1, 1, -1, 1, -1] 8 (by decide +kernel)
  · right
    exact TinySix.ban (bidirected_signed_canonical bidirected_prism_src bidirected_prism_tgt ![1, 1, -1, 1, 1, -1, 1, -1, 1] (by decide)) ![-1, 1, -1, 1, -1, 1] 7 (by decide +kernel)
  · right
    exact TinySix.ban (bidirected_signed_canonical bidirected_prism_src bidirected_prism_tgt ![1, 1, -1, 1, 1, -1, 1, -1, -1] (by decide)) ![1, -1, 1, 1, -1, 1] 6 (by decide +kernel)
