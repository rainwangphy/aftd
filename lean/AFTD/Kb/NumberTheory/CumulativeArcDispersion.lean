import AFTD.Prelude
import AFTD.Kb.NumberTheory.StageArcDispersion

/-!
# cumulative_arc_dispersion

Topic: elementary_number_theory   Node: 93f32cbbc166

Provenance: formalization of a published result. Source: arXiv:2611.40197 Def. 3.1

For a natural number p and residue r in ZMod p, the cumulative circular arc-length dispersion Phi(p,r) is the sum of stage dispersions phi_{p,r}(h) over all stages h in Finset.Icc 1 p.
-/

/-- Cumulative circular arc-length dispersion Phi(p, r) = sum_{h=1}^p phi_{p,r}(h). -/
def cumulative_arc_dispersion (p : ℕ) (r : ZMod p) : ℕ :=
  ∑ h ∈ Finset.Icc 1 p, stage_arc_dispersion p r h
