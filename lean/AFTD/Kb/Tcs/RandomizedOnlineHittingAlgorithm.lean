import AFTD.Prelude

/-!
# RandomizedOnlineHittingAlgorithm

Topic: online_algorithms   Node: d8d6507b9cdf

Provenance: formalization of a published result. Source: arXiv:2611.31034, Definition 4 and Definition 5

Given an ambient type α, a request type Req, a finite ground set P : Finset α, and a hitting relation hits : α → Req → Prop, a RandomizedOnlineHittingAlgorithm packages a sample space Ω : Type*, a measurable space mΩ on Ω, a probability measure μ on Ω, a policy run : Ω → List Req → Finset α satisfying run ω reqs ⊆ P, monotonicity under appending single requests run ω reqs ⊆ run ω (reqs ++ [R]), feasibility that for every request R ∈ reqs meeting P there is p ∈ run ω reqs with hits p R, and measurability of the real-valued cardinality fun ω => ((run ω reqs).card : ℝ) for each reqs.
-/

/-- A randomized online hitting set algorithm maintaining a monotone subset of a finite ground set hitting arriving requests. -/
structure RandomizedOnlineHittingAlgorithm (α Req : Type*) (P : Finset α) (hits : α → Req → Prop) where
  Ω : Type*
  mΩ : MeasurableSpace Ω
  μ : MeasureTheory.Measure Ω
  hμ : MeasureTheory.IsProbabilityMeasure μ
  run : Ω → List Req → Finset α
  subset_ground : ∀ ω reqs, run ω reqs ⊆ P
  monotone : ∀ ω reqs R, run ω reqs ⊆ run ω (reqs ++ [R])
  hits_requests : ∀ ω reqs, ∀ R ∈ reqs, (∃ p ∈ P, hits p R) → ∃ p ∈ run ω reqs, hits p R
  measurable_card : ∀ reqs, Measurable (fun ω => ((run ω reqs).card : ℝ))
