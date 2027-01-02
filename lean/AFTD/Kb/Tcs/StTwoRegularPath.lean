import AFTD.Prelude
import AFTD.Kb.Tcs.StPathDegrees
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# st_two_regular_path

Topic: graphs   Node: 40903d964212

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md.

A finite graph component with two specified distinct vertices of degree one and all other vertices of degree two admits a simple path between the specified vertices visiting the entire component. The set U is closed under adjacency and contained in every adjacency-closed set through the first vertex.
-/

open SimpleGraph SimpleGraph.Walk
open scoped Classical

theorem st_two_regular_path {V : Type*} [Fintype V] (G : SimpleGraph V) {x y : V}
    (xy : x ≠ y) (U : Set V) (hx : x ∈ U) (hy : y ∈ U)
    (deg : ∀ u ∈ U, {v | G.Adj u v}.ncard = if u = x ∨ u = y then 1 else 2)
    (closed : ∀ u ∈ U, ∀ v, G.Adj u v → v ∈ U)
    (conn : ∀ A : Set V, x ∈ A → (∀ u ∈ A, ∀ v, G.Adj u v → v ∈ A) → U ⊆ A) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ ∀ u ∈ U, u ∈ Q.support := by
  have reach : U ⊆ {v | G.Reachable x v} := by
    refine conn {v | G.Reachable x v} Reachable.rfl ?_
    intro u hu v huv
    exact Reachable.trans hu huv.reachable
  have inside (u : V) (r : G.Reachable x u) : u ∈ U := by
    rw [reachable_iff_reflTransGen] at r
    induction r with
    | refl => exact hx
    | tail _ e ih => exact closed _ ih _ e
  have rxy : G.Reachable x y := reach hy
  obtain ⟨Q, hQ⟩ := rxy.exists_isPath
  have cover : U ⊆ {v | v ∈ Q.support} := by
    refine conn {v | v ∈ Q.support} Q.start_mem_support ?_
    intro u hu v huv
    have inU := inside u (Q.takeUntil u hu).reachable
    have sub : {w | Q.toSubgraph.Adj u w} ⊆ {w | G.Adj u w} :=
      fun _ h => Q.toSubgraph.adj_sub h
    have eq := Set.eq_of_subset_of_ncard_le sub
      ((deg u inU).trans (st_path_degrees xy Q hQ u hu).symm).le
    have h : Q.toSubgraph.Adj u v := eq.symm.subset huv
    exact mem_support_of_adj_toSubgraph h.symm
  exact ⟨Q, hQ, fun _ hu => cover hu⟩
