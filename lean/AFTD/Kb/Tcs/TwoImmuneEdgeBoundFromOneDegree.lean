import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneMinDegreeGeThree
import AFTD.Kb.Tcs.TwoImmuneEdgeHighDegreeEndpoint
import AFTD.Kb.Tcs.GraphIsDImmune

/-!
# two_immune_edge_bound_from_one_degree

Topic: graphs   Node: a78335263965

Provenance: helper lemma. OP-2092, Question 1 in https://arxiv.org/html/2611.26556v1. Campaign IN-1384.

For every vertex h in a finite 2-immune simple graph on n ≥ 2 vertices with m edges, 3 deg(h)+8(n−1) ≤ 5m. In particular a universal vertex gives 11(n−1) ≤ 5m.
-/

open Finset
open scoped Classical

open scoped Classical in
theorem two_immune_edge_bound_from_one_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 2 ≤ Fintype.card V) (h : V) :
    3*G.degree h + 8*(Fintype.card V - 1) ≤ 5*G.edgeFinset.card := by
  classical
  let X := (Finset.univ : Finset V).erase h
  let L := X.filter (fun u => G.degree u = 3)
  have size : X.card = Fintype.card V - 1 := by simp [X]
  have total : (∑ u ∈ X, G.degree u) + G.degree h = 2*G.edgeFinset.card :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ h)).trans G.sum_degrees_eq_twice_card_edges
  have first := Finset.sum_le_sum (s := X) (f := fun _ => 4) (g := fun u => G.degree u + (if G.degree u = 3 then 1 else 0))
    (by intro u _; have := two_immune_min_degree_ge_three G imm hn u; split <;> omega)
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib,Finset.sum_boole] at first
  change X.card*4 ≤ (∑ u ∈ X, G.degree u) + L.card at first
  let A := fun u => G.incidenceFinset u \ G.incidenceFinset h
  have two (u : V) (hu : u ∈ L) : 2 ≤ (A u).card := by
    have e := Finset.mem_filter.mp hu
    have uh := Finset.ne_of_mem_erase e.1
    have sub : G.incidenceFinset u ∩ G.incidenceFinset h ⊆ {s(u,h)} := by
      intro z hz; obtain ⟨zu,zh⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_singleton.mpr ((G.incidenceSet_inter_incidenceSet_subset uh)
        ⟨(G.mem_incidenceFinset _ _).mp zu,(G.mem_incidenceFinset _ _).mp zh⟩)
    have le := Finset.card_le_card sub
    simp only [Finset.card_singleton] at le
    have c := Finset.card_sdiff_add_card_inter (G.incidenceFinset u) (G.incidenceFinset h)
    rw [G.card_incidenceFinset_eq_degree,e.2] at c
    dsimp [A]; omega
  have dis : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → Disjoint (A u) (A v) := by
    intro u hu v hv uv
    apply Finset.disjoint_left.mpr
    intro z zu zv
    have e := G.adj_of_mem_incidenceSet uv ((G.mem_incidenceFinset _ _).mp (Finset.mem_sdiff.mp zu).1)
      ((G.mem_incidenceFinset _ _).mp (Finset.mem_sdiff.mp zv).1)
    have := two_immune_edge_high_degree_endpoint G imm e
    have := (Finset.mem_filter.mp hu).2; have := (Finset.mem_filter.mp hv).2; omega
  have sub : L.biUnion A ⊆ G.edgeFinset \ G.incidenceFinset h := by
    intro z hz; obtain ⟨u,_,zu⟩ := Finset.mem_biUnion.mp hz
    have e := Finset.mem_sdiff.mp zu
    exact Finset.mem_sdiff.mpr ⟨G.incidenceFinset_subset u e.1,e.2⟩
  have l := Finset.card_le_card sub
  rw [Finset.card_biUnion (by intro u hu v hv uv; exact dis u hu v hv uv),
    Finset.card_sdiff_of_subset (G.incidenceFinset_subset h),G.card_incidenceFinset_eq_degree] at l
  have m := Finset.sum_le_sum (s := L) (f := fun _ => 2) (g := fun u => (A u).card) two
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at m
  have hd := G.degree_le_card_edgeFinset h
  omega
