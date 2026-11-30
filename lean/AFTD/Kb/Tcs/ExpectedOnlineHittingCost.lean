import AFTD.Prelude
import AFTD.Kb.Tcs.RandomizedOnlineHittingAlgorithm

/-!
# expected_online_hitting_cost

Topic: online_algorithms   Node: 5ebe34aa6a5c

Provenance: formalization of a published result. Source: arXiv:2611.31034, Definition 5

The expected hitting cost of a randomized online algorithm alg on a request sequence reqs is the Bochner integral of the cardinality of the maintained hitting set (alg.run ω reqs).card as a real number over the algorithm's probability space (Ω, alg.μ).
-/

/-- The expected hitting set size of a randomized online algorithm on a request sequence. -/
noncomputable def expected_online_hitting_cost {α Req : Type*} {P : Finset α} {hits : α → Req → Prop}
    (alg : RandomizedOnlineHittingAlgorithm α Req P hits) (reqs : List Req) : ℝ := letI := alg.mΩ
   ∫ ω, ((alg.run ω reqs).card : ℝ) ∂alg.μ
