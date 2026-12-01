import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeCopWinOfVertexWithoutNeighborhoodDiamondCore
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.IsPkFree

/-!
# pk_free_cop_win_of_vertex_degree_at_most_three

Topic: graphs   Node: 673300c00435

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

For k at least six, a single vertex of degree at most three suffices for the k minus three cop bound in a finite connected graph with no induced k-vertex path.
-/

theorem pk_free_cop_win_of_vertex_degree_at_most_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) {k : ℕ} (hk : 6≤k) (hp : IsPkFree G k) (b : V)
    (low : G.degree b≤3) : HasCopWinStrategy G (k-3) := by
  classical
  apply pk_free_cop_win_of_vertex_without_neighborhood_diamond_core G hc hk hp b
  rintro ⟨S,⟨v,hv⟩,_,each⟩
  obtain ⟨t,_,p,_,q,_,vt,pv,pt,qv,qt,pq,bv,bt,bp,bq,_⟩ := each v hv
  have sub : ({v,t,p,q} : Finset V)⊆G.neighborFinset b := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> simpa
  have le := Finset.card_le_card sub
  simp [vt,Ne.symm pv,Ne.symm pt,Ne.symm qv,Ne.symm qt,pq] at le
  omega
