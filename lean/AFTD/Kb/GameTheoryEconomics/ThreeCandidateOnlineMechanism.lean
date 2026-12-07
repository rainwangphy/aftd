import AFTD.Prelude

/-!
# ThreeCandidateOnlineMechanism

Topic: social_choice   Node: e28505bf6a00

Provenance: formalization of a published result. Source: arXiv:2611.25709 Distortion in Online Voting, Section 2

A randomized online voting mechanism for three sequentially arriving candidates and a voter set V. Full preference profiles are modeled as permutation profiles `prof : V → Equiv.Perm (Fin 3)`, where voter v prefers candidate c over c' if `(prof v).symm c < (prof v).symm c'`. At round 2, given the boolean profile indicating whether each voter prefers candidate 0 over candidate 1, the mechanism chooses candidate 0 as incumbent with probability `p : (V → Bool) → ℝ` (between 0 and 1). At round 3, given the full permutation profile, it outputs winner probabilities `w prof : Fin 3 → ℝ` summing to 1, subject to the irrevocable incumbent constraints that candidate 0 wins with probability at most p and candidate 1 with probability at most 1 - p.
-/

/-- A randomized online voting mechanism for three sequentially arriving candidates and voter set V. -/
structure ThreeCandidateOnlineMechanism (V : Type*) where
  p : (V → Bool) → ℝ
  hp_nonneg : ∀ b, 0 ≤ p b
  hp_le_one : ∀ b, p b ≤ 1
  w : (V → Equiv.Perm (Fin 3)) → Fin 3 → ℝ
  hw_nonneg : ∀ prof c, 0 ≤ w prof c
  hw_sum : ∀ prof, ∑ c : Fin 3, w prof c = 1
  hw_incumbent_0 : ∀ prof,
    w prof 0 ≤ p (fun v => decide ((prof v).symm 0 < (prof v).symm 1))
  hw_incumbent_1 : ∀ prof,
    w prof 1 ≤ 1 - p (fun v => decide ((prof v).symm 0 < (prof v).symm 1))
