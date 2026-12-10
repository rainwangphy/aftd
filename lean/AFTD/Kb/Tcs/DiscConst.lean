import AFTD.Prelude
import AFTD.Kb.Tcs.DiscSignClass
import AFTD.Kb.Tcs.DiscCutoff

/-!
# discConst

Topic: combinatorics   Node: 04833fa38557

Provenance: formalization of a published result. Source: arXiv:2612.12000 (1.7) -- Discrete sign uncertainty constants and their limits

The discrete sign uncertainty constant on ZMod (2q+1) with sign parameter s, defined as the infimum of cutoff thresholds k for which there exists an admissible function in the discrete sign uncertainty class.
-/

/-- The discrete sign uncertainty constant on ZMod (2q+1) with sign parameter s. -/
noncomputable def discConst (s : ℝ) (q : ℕ) : ℕ := sInf {k : ℕ | ∃ f ∈ discSignClass s q, discCutoff s q f k}
