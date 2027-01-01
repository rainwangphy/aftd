import AFTD.Prelude
import AFTD.Kb.Tcs.IsHamiltonPathTournamentDesign
import AFTD.Kb.Tcs.UniquelyK4SaturatedMaxDegreeSixOrderTwelve

/-!
# hamilton_path_tournament_design_one

Topic: combinatorics   Node: 4d232189ee90

Provenance: helper lemma. scout/2612-48446-existence-of-skew-starters-in-cyclic-groups.md:1758

There exists a Hamilton path tournament design on 2 teams (v = 1).
-/

/-- Existence of a trivial Hamilton path tournament design on 2 teams (v = 1). -/
theorem hamilton_path_tournament_design_one :
    ∃ A : Fin 1 → Fin (2 * 1 - 1) → Sym2 (ZMod 1 × Fin 2), is_hamilton_path_tournament_design 1 A := by
  refine ⟨fun _ _ => s(((0 : ZMod 1), (0 : Fin 2)), ((0 : ZMod 1), (1 : Fin 2))), ⟨by decide, by decide, by decide, ?_⟩⟩
  intro r
  use fun i => ((0 : ZMod 1), i)
  refine ⟨fun _ _ h => Prod.ext_iff.mp h |>.2, ?_⟩
  revert r
  decide
