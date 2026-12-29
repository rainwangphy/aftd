import AFTD.Prelude
import AFTD.Kb.Tcs.SteinerForestInstance

/-!
# steiner_forest_two_vertex_single_pair_instance

Topic: approximation   Node: 59cbc72021fb

Provenance: helper lemma. step towards steiner_forest_uniform_demand_cut_lp_gap_tends_to_one

The concrete single-pair Steiner forest instance on two vertices: V = Fin 2, G = the complete graph (the single edge s(0,1)), every pair cost 1, and P = {s(0,1)}.
-/

open Classical in
/-- Two-vertex, single-pair, unit-cost Steiner forest instance; a witnessed inhabitant of SteinerForestInstance whose LP value is positive. -/
noncomputable def steiner_forest_two_vertex_single_pair_instance : SteinerForestInstance where
  V := Fin 2
  fintypeV := inferInstance
  decEqV := inferInstance
  G := ⊤
  c := fun _ => 1
  c_nonneg := by intro e; norm_num
  P := {s(0, 1)}
  P_nonempty := by simp
  P_distinct := by
    intro u v h
    simp only [Finset.mem_singleton] at h
    have h' := Sym2.eq_iff.mp h
    rintro rfl
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Fin.zero_ne_one (h1.symm.trans h2)
    · exact Fin.zero_ne_one (h2.symm.trans h1)
  P_reachable := by
    intro u v h
    exact SimpleGraph.reachable_top (u := u) (v := v)
