import AFTD.Prelude
import AFTD.Kb.Tcs.K33TripleGridFamily

/-!
# k33_triple_grid_minimal_transversal

Topic: graphs   Node: bbaf45bb0b30

Provenance: helper lemma. step towards op_3631_triple_transversal_weight_upper_bound

A subset T of the 3x3 grid is a minimal transversal of the K3,3 grid family when T meets every row and column and no proper subset of T does.
-/

/-- Predicate: T is an inclusion-minimal transversal of k33_triple_grid_family. -/
def k33_triple_grid_minimal_transversal (T : Finset (Fin 3 × Fin 3)) : Prop := (∀ E ∈ k33_triple_grid_family, (T ∩ E).Nonempty) ∧
    ∀ U ⊂ T, ¬ ∀ E ∈ k33_triple_grid_family, (U ∩ E).Nonempty
