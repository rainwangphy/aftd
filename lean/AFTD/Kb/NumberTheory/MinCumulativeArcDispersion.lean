import AFTD.Prelude
import AFTD.Kb.NumberTheory.CumulativeArcDispersion

/-!
# min_cumulative_arc_dispersion

Topic: elementary_number_theory   Node: a9d6ecbfd1b8

Provenance: formalization of a published result. Source: arXiv:2611.40197 Sec. 1

For a natural number p, the minimal cumulative circular arc-length dispersion m(p) is the minimum of cumulative_arc_dispersion p r over all units r in (ZMod p)ˣ when 2 ≤ p, and 0 otherwise.
-/

/-- Minimal cumulative circular arc-length dispersion m(p) = min_{r in (ZMod p)ˣ} Phi(p, r) for p >= 2. -/
def min_cumulative_arc_dispersion (p : ℕ) : ℕ :=
  if hp : 2 ≤ p then
    have : NeZero p := ⟨by omega⟩
    Finset.min' (Finset.image (fun (r : (ZMod p)ˣ) => cumulative_arc_dispersion p (r : ZMod p)) Finset.univ)
      ⟨cumulative_arc_dispersion p (1 : (ZMod p)ˣ), Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩⟩
  else 0
