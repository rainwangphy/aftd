import AFTD.Prelude
import AFTD.Kb.Tcs.CopWinOfGuardHandoffToInducedPrefix
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom

/-!
# pk_free_six_guarded_far_component_boundary_handoff

Topic: graphs   Node: ca6bab04046a

Provenance: helper lemma. The guarded-region prefix strategy applied to the six-vertex path-free universal-gate branch.

Three cops stacked at y catch a robber in a connected region outside the closed neighborhood of y if y guards its boundary and there is a boundary neighbor z touching the region and an induced prefix z-y-t with t anticomplete to the region.
-/

theorem pk_free_six_guarded_far_component_boundary_handoff {V : Type*} (G : SimpleGraph V) (hc : G.Connected) (hp : IsPkFree G 6) (S : Set V) (conn : (G.induce S).Preconnected) (y z t : V) (zy : G.Adj z y) (yt : G.Adj y t) (zt : ¬G.Adj z t) (away : ∀ x∈S, x≠y ∧ ¬G.Adj y x) (past : ∀ x∈S, ¬G.Adj t x) (meet : ∃ x∈S, G.Adj z x) (boundary : ∀ x∈S, ∀ w, G.Adj x w → w∉S → w=y ∨ G.Adj y w) : ∀ r∈S, CopsCanWinFrom G 3 ![y,y,y] r := by
  classical
  have zne := zy.ne
  have yne := yt.ne
  have znt : z≠t := by
    obtain ⟨x,hx,zx⟩ := meet
    intro eq
    exact past x hx (eq ▸ zx)
  let P : SimpleGraph.pathGraph 3 ↪g G := {
    toFun := ![z,y,t]
    inj' := by intro i j e; fin_cases i <;> fin_cases j <;> simp_all
    map_rel_iff' := by
      intro i j
      change G.Adj (![z,y,t] i) (![z,y,t] j) ↔ _
      fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj,G.adj_comm] }
  let C : Fin 3 → V := ![y,y,y]
  let M : Finset (Fin 3) := {1,2}
  have outside (x) (hx : x∈S) : x≠z ∧ x≠y ∧ x≠t := by
    refine ⟨?_,(away x hx).1,?_⟩
    · rintro rfl
      exact (away x hx).2 zy.symm
    · rintro rfl
      exact (away x hx).2 yt
  have guard (x) (hx : x∈S) (w) (e : G.Adj x w) (out : w∉S) :
      ∃ i∉M, C i=w ∨ G.Adj (C i) w := by
    refine ⟨0,by decide,?_⟩
    exact (boundary x hx w e out).imp Eq.symm id
  apply cop_win_of_guard_handoff_to_induced_prefix G hc hp (d:=2) P S conn C M (by decide) (by decide)
  · intro x hx i
    fin_cases i <;> first | exact (outside x hx).1 | exact (outside x hx).2.1 | exact (outside x hx).2.2
  · intro x hx i ni
    fin_cases i
    · exact (ni rfl).elim
    · exact fun e => (away x hx).2 e.symm
    · exact fun e => past x hx e.symm
  · exact meet
  · exact fun x hx w e out => Or.inl (guard x hx w e out)
  · exact Or.inl guard
