import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneMinDegreeGeThree
import AFTD.Kb.Tcs.TwoImmuneEdgeHighDegreeEndpoint
import AFTD.Kb.Tcs.TwoImmuneFourVertexHasAtMostOneCubicNeighborOfIndependentNeighbors
import AFTD.Kb.Tcs.GraphIsDImmune

/-!
# two_immune_bipartite_hub_sharp_edge_bound

Topic: graphs   Node: 7e2165c0db9b

Provenance: original. Related work: OP-2092, Question 1 of https://arxiv.org/html/2611.26556v1; campaign IN-1384.

Every finite 2-immune bipartite simple graph on at least five vertices having a vertex adjacent to the entire opposite part satisfies 7|E| ≥ 15(|V|−1).
-/

open Finset
open scoped Classical
namespace ImmuneCharge2092
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

noncomputable def pay (u v : V) : ℕ :=
  (if G.Adj u v ∧ 4 ≤ G.degree v then 1 else 0) +
  (if G.Adj u v ∧ 4 ≤ G.degree v ∧ G.degree u = 3 then 1 else 0)

theorem row (immune : graph_is_d_immune G 2) (hn : 4 ≤ Fintype.card V) (Y : Finset V)
    (u : V) (covers : ∀ v, G.Adj u v → v ∈ Y)
    (tri : ∀ v w, G.Adj u v → G.Adj u w → ¬G.Adj v w) :
    15 ≤ 3 * G.degree u + ∑ v ∈ Y, pay G u v := by
  classical
  let N := G.neighborFinset u
  have dmin := two_immune_min_degree_ge_three G immune (by omega)
  have d := dmin u
  have e : (Y.filter fun v => G.Adj u v ∧ 4 ≤ G.degree v) =
      N.filter (fun v => 4 ≤ G.degree v) := by
    ext v
    simp only [Finset.mem_filter,N,SimpleGraph.mem_neighborFinset]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨covers v h.1,h⟩
  simp only [pay,Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id,e]
  by_cases hd : G.degree u = 3
  · simp only [hd, and_true, e]
    have allN : N.filter (fun v => 4 ≤ G.degree v) = N := by
      apply Finset.filter_true_of_mem
      intro v h
      have := two_immune_edge_high_degree_endpoint G immune ((G.mem_neighborFinset u v).mp h)
      omega
    rw [allN]
    have cardN : N.card = G.degree u := G.card_neighborFinset_eq_degree u
    omega
  by_cases hd' : G.degree u = 4
  · have one := two_immune_four_vertex_has_at_most_one_cubic_neighbor_of_independent_neighbors G immune hn u hd' tri
    have eq : N.filter (fun v => ¬ 4 ≤ G.degree v) = N.filter (fun v => G.degree v = 3) := by
      ext v
      simp only [Finset.mem_filter]
      have dm := dmin v
      have he : (¬4 ≤ G.degree v) ↔ G.degree v = 3 := by omega
      rw [he]
    have split := Finset.card_filter_add_card_filter_not (s := N) (fun v => 4 ≤ G.degree v)
    rw [eq] at split
    have cardN : N.card = G.degree u := G.card_neighborFinset_eq_degree u
    change (N.filter (fun v => G.degree v = 3)).card ≤ 1 at one
    omega
  omega

theorem col (immune : graph_is_d_immune G 2) (hn : 4 ≤ Fintype.card V) (X : Finset V)
    (v h : V) (hh : h ∉ X) (edge : G.Adj v h)
    (tri : ∀ u w, G.Adj v u → G.Adj v w → ¬G.Adj u w) :
    12 + (∑ u ∈ X, pay G u v) ≤ 4 * G.degree v := by
  classical
  have d := two_immune_min_degree_ge_three G immune (by omega) v
  by_cases hv : 4 ≤ G.degree v
  · simp only [pay,hv,true_and,and_true,Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id]
    let N := G.neighborFinset v
    let A := X.filter (fun u => G.Adj u v)
    let B := X.filter (fun u => G.Adj u v ∧ G.degree u = 3)
    have hAn : insert h A ⊆ N := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact (G.mem_neighborFinset _ _).mpr edge
      · exact (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hw').2.symm
    have hB : B ⊆ A := fun w hw => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hw).1,(Finset.mem_filter.mp hw).2.1⟩
    have cardA := Finset.card_le_card hAn
    have fresh : h ∉ A := fun hx => hh (Finset.mem_filter.mp hx).1
    rw [Finset.card_insert_of_notMem fresh] at cardA
    have cardN : N.card = G.degree v := G.card_neighborFinset_eq_degree v
    have cardB := Finset.card_le_card hB
    change 12 + (A.card + B.card) ≤ 4 * G.degree v
    by_cases hd : G.degree v = 4
    · have one := two_immune_four_vertex_has_at_most_one_cubic_neighbor_of_independent_neighbors G immune hn v hd tri
      have inc : B ⊆ N.filter (fun u => G.degree u = 3) := by
        intro w hw
        have e := (Finset.mem_filter.mp hw).2
        exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.1.symm,e.2⟩
      have bound := (Finset.card_le_card inc).trans one
      omega
    omega
  · simp [pay,hv]
    omega
end ImmuneCharge2092

open scoped Classical in
theorem two_immune_bipartite_hub_sharp_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (immune : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (P : Finset V) (bip : G.IsBipartiteWith (P : Set V) ((Pᶜ : Finset V) : Set V))
    (h : V) (hh : h ∈ P) (hub : ∀ v ∈ Pᶜ, G.Adj h v) :
    15 * (Fintype.card V - 1) ≤ 7 * G.edgeFinset.card := by
  classical
  let X := P.erase h
  let Y := Pᶜ
  have h4 : 4 ≤ Fintype.card V := by omega
  have xa : ∀ u ∈ P, ∀ v, G.Adj u v → v ∈ Y :=
    fun _ hu _ e => bip.mem_of_mem_adj hu e
  have ya : ∀ v ∈ Y, ∀ u, G.Adj v u → u ∈ P :=
    fun _ hv _ e => bip.mem_of_mem_adj' hv e.symm
  have triX (u : V) (hu : u ∈ P) : ∀ v w, G.Adj u v → G.Adj u w → ¬G.Adj v w := by
    intro v w e f g
    exact (Finset.mem_compl.mp (xa _ hu _ f)) (ya _ (xa _ hu _ e) _ g)
  have triY (v : V) (hv : v ∈ Y) : ∀ u w, G.Adj v u → G.Adj v w → ¬G.Adj u w := by
    intro u w e f g
    exact (Finset.mem_compl.mp (xa _ (ya _ hv _ e) _ g)) (ya _ hv _ f)
  have eX := Finset.sum_le_sum (s := X) (f := fun _ => 15)
    (g := fun u => 3 * G.degree u + ∑ v ∈ Y, ImmuneCharge2092.pay G u v)
    (fun u hu => ImmuneCharge2092.row G immune h4 Y u (xa _ (Finset.mem_of_mem_erase hu)) (triX _ (Finset.mem_of_mem_erase hu)))
  have eY := Finset.sum_le_sum (s := Y)
    (f := fun v => 12 + ∑ u ∈ X, ImmuneCharge2092.pay G u v) (g := fun v => 4 * G.degree v)
    (fun v hv => ImmuneCharge2092.col G immune h4 X v h (Finset.notMem_erase _ _) (hub _ hv).symm (triY _ hv))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at eX eY
  rw [Finset.sum_comm] at eY
  have hY : ∑ v ∈ Y, G.degree v = G.edgeFinset.card := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' bip
  have hP : ∑ u ∈ P, G.degree u = G.edgeFinset.card := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges bip
  have hX : (∑ u ∈ X, G.degree u) + G.degree h = G.edgeFinset.card := (Finset.sum_erase_add _ _ hh).trans hP
  have neigh : G.neighborFinset h = Y := by
    ext v
    exact (G.mem_neighborFinset h v).trans ⟨xa _ hh _, hub v⟩
  have hdeg : Y.card = G.degree h := neigh ▸ G.card_neighborFinset_eq_degree h
  have hs : X.card = P.card - 1 := Finset.card_erase_of_mem hh
  have hsum : P.card + Y.card = Fintype.card V := Finset.card_add_card_compl P
  have hp := Finset.card_pos.mpr (show P.Nonempty from ⟨h,hh⟩)
  omega
