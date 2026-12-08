import AFTD.Prelude

/-!
# IsProperCrossingAt

Topic: graphs   Node: c3cd2169ce60

Provenance: helper lemma. helper encoding of 'proper crossing' in the definition of a thrackle, arXiv:2612.06932 (Decagon pairs and an improved upper bound for thrackleable graphs), Sec. 1

For sets A, B in the plane ℝ × ℝ and a point p, IsProperCrossingAt A B p says that A and B cross properly (transversally, not touching) at p in the topological sense: there is an open partial homeomorphism h of ℝ × ℝ with p in its source, h p = (0, 0), target the open square {q | |q.1| < 1 ∧ |q.2| < 1}, mapping A ∩ h.source onto the horizontal diameter {q | |q.1| < 1 ∧ q.2 = 0} and B ∩ h.source onto the vertical diameter {q | q.1 = 0 ∧ |q.2| < 1}.
-/

def IsProperCrossingAt (A B : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop :=
  ∃ h : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), p ∈ h.source ∧ h p = (0, 0) ∧
    h.target = {q : ℝ × ℝ | |q.1| < 1 ∧ |q.2| < 1} ∧
    h '' (A ∩ h.source) = {q : ℝ × ℝ | |q.1| < 1 ∧ q.2 = 0} ∧
    h '' (B ∩ h.source) = {q : ℝ × ℝ | q.1 = 0 ∧ |q.2| < 1}
