import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ThreeCandidateOnlineMechanism
import AFTD.Kb.GameTheoryEconomics.TotalDistance

/-!
# three_candidate_online_mechanism_distortion_le

Topic: social_choice   Node: 94fcbe03b8f3

Provenance: formalization of a published result. Source: arXiv:2611.25709 Distortion in Online Voting, Section 2

A three-candidate online mechanism M for n voters has metric distortion at most D if for every pseudometric space X, every voter placement fV : Fin n → X, every candidate placement fC : Fin 3 → X, every metric-consistent preference profile prof : Fin n → Equiv.Perm (Fin 3), and every candidate opt : Fin 3, the expected social cost under M is at most D times the total distance from all voters to opt.
-/

/-- Predicate that an online mechanism M on n voters achieves metric distortion at most D. -/
def three_candidate_online_mechanism_distortion_le
    (n : ℕ) (M : ThreeCandidateOnlineMechanism (Fin n)) (D : ℝ) : Prop :=
  ∀ (X : Type) [PseudoMetricSpace X]
    (fV : Fin n → X) (fC : Fin 3 → X)
    (prof : Fin n → Equiv.Perm (Fin 3))
    (_h_metric : ∀ (v : Fin n) (c c' : Fin 3),
      (prof v).symm c < (prof v).symm c' → dist (fV v) (fC c) ≤ dist (fV v) (fC c'))
    (opt : Fin 3),
    (∑ c : Fin 3, M.w prof c * total_distance fV fC c) ≤
      D * total_distance fV fC opt
