import AFTD.Prelude
import AFTD.Kb.Tcs.Op309NqBaseList

/-!
# op309_nq_rel

Topic: graphs   Node: d00660db75cc

Provenance: helper lemma. step towards op309_girth6_near_quarter_bad_p3_forest

The directed adjacency relation of the cyclic cover: same copy and a base edge other than (6,15), or vertex 6 of copy i joined to vertex 15 of copy i+1 modulo t.
-/

/-- Directed adjacency relation of the cyclic cover of the base graph with the port edge rewired. -/
def op309_nq_rel (t : ℕ) (u v : Fin t × Fin 16) : Prop := (u.1 = v.1 ∧ ((u.2, v.2) ∈ op309_nq_base_list ∨ (v.2, u.2) ∈ op309_nq_base_list)) ∨
  (u.2 = 6 ∧ v.2 = 15 ∧ (v.1 : ℕ) = ((u.1 : ℕ) + 1) % t)
