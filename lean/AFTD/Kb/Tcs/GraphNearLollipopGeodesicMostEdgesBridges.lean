import AFTD.Prelude
import AFTD.Kb.Tcs.GraphNearLollipopGeodesicComplement
import AFTD.Kb.Tcs.GraphGeodesicBridgesOfConcentratedComplement
import AFTD.Kb.Tcs.GraphDenseVertexSetHasDiameterTwoMajority
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# graph_near_lollipop_geodesic_most_edges_bridges

Topic: graphs   Node: e882d87d35d7

Provenance: helper lemma. Near-extremal graph structure for OP-2435, arXiv:2611.34295, section 3, and the fixed-size distance comparison in https://arxiv.org/html/2411.13439v1, section 4.

For an isometric path leaving at least n/5 vertices and at most p+s vertices, a graph with binom(p,2) or more edges has at most 40s+130 possible nonbridge positions on that path.
-/

open Finset

theorem graph_near_lollipop_geodesic_most_edges_bridges (n p d s : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hc : G.Connected) (hp : 1 ≤ p) (hpn : p ≤ n) (hm : p.choose 2 ≤ G.edgeFinset.card)
    (hd : n ≤ p+d+1+s) (v : Fin (d+1) → Fin n) (hgeo : ∀ i j, G.dist (v i) (v j)=Nat.dist i.val j.val)
    (hdense : n ≤ 5*(n-(d+1))) (hleft : d+1<n) :
    ∃ E : Finset ℕ, E.card ≤ 40*s+130 ∧ ∀ i : Fin d, i.val∉E → G.IsBridge s(v i.castSucc,v i.succ) := by
  classical
  let C := (univ.image v)ᶜ
  let missing := ∑ x∈C, ∑ y∈C, if x≠y ∧ ¬G.Adj x y then 1 else 0
  obtain ⟨hsize,hM⟩ := graph_near_lollipop_geodesic_complement n p d s G hp hpn hm hd v hgeo
  change C.card+d+1=n at hsize
  change missing ≤ 2*n*s+6*n at hM
  obtain ⟨B,hBC,hB,hsmall⟩ := graph_dense_vertex_set_has_diameter_two_majority G C
  change C.card*B.card ≤ 2*(missing+C.card) at hB
  obtain ⟨E,hE,hprop⟩ := graph_geodesic_bridges_of_concentrated_complement G hc d v hgeo (C\B) B (by
    intro x hx
    have hxc : x∈C := mem_compl.mpr hx
    by_cases he : x∈B
    · exact Or.inr he
    · exact Or.inl (mem_sdiff.mpr ⟨hxc,he⟩)) hsmall
  have hpc : n ≤ 5*C.card := by omega
  have hns := Nat.mul_le_mul_right s hpc
  have hpos : 0 < C.card := by omega
  have bound : C.card*B.card ≤ C.card*(20*s+62) := by nlinarith only [hB,hM,hpc,hns]
  have hb := Nat.le_of_mul_le_mul_left bound hpos
  exact ⟨E,by omega,hprop⟩
