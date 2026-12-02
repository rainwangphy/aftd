import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneDominatingCoreDensityGapWithoutSevenVertexAttachment
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.C

/-!
# two_immune_sparse_graph_has_large_noncubic_domination_number_or_seven_vertex_attachment

Topic: graphs   Node: 64b5e01804d8

Provenance: helper lemma. Original partial result toward OP-2092, Question 1 of arXiv:2611.26556. Related work on bounded-degree cuts: doi:10.4230/LIPIcs.IPEC.2019.19.

If a finite simple 2-immune graph on n ≥ 5 vertices violates 7m ≥ 15(n−1), then every nonempty set of k noncubic vertices dominating the noncubic vertices satisfies 6(n−k)+22+154e(S)+63r(S) ≤ 330(k−1), where e(S) counts internal edges and r(S) counts repeated incidences from S to cubic vertices, or it has an attachment at one set member p. The attachment consists of three outside noncubic vertices with exactly the same four cubic neighbors and the neighbor p, and those four cubic vertices have precisely the three outside vertices as neighbors. In particular in the absence of the attachment a dominating pair gives n ≤ 51, and an adjacent dominating pair gives n ≤ 24.
-/

open Finset
open scoped Classical
noncomputable section
namespace Domination2092
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem pair_arithmetic (n m e : ℕ) (order : 5≤n) (gap : 48*(n-2)+22*e≤22*m)
    (under : 7*m<15*(n-1)) : n≤51 ∧ (0<e → n≤24) := by
  constructor
  · have hi : n≤53 := by omega
    by_contra! bad
    have lo : 52≤n := by omega
    interval_cases n <;> omega
  · intro edge
    have hi : n≤27 := by omega
    by_contra! bad
    have lo : 25≤n := by omega
    interval_cases n <;> omega

theorem kernel_general (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (non : S.Nonempty) (dom : ∀ v∈out G S,(near G v S).Nonempty)
    (under : 7*G.edgeFinset.card<15*(Fintype.card V-1)) :
    (6*(Fintype.card V-S.card)+22+154*inner G S+63*(inc G S (cubes G)-(seen G S).card) ≤ 330*(S.card-1) ∧
      (S.card=2 → Fintype.card V≤51 ∧ (0 < inner G S → Fintype.card V≤24))) ∨ blade G S := by
  rcases stability_general G imm hn S sub dom with gap|block
  · left
    have c := Finset.card_le_univ S
    have p := Finset.card_pos.mpr non
    constructor
    · omega
    · intro pair
      exact pair_arithmetic (Fintype.card V) G.edgeFinset.card (inner G S) hn (by omega) under
  · exact Or.inr block

theorem kernel (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (sz : S.card=2) (dom : ∀ v∈out G S,(near G v S).Nonempty)
    (under : 7*G.edgeFinset.card<15*(Fintype.card V-1)) : Fintype.card V≤51 ∨ blade G S := by
  rcases kernel_general G imm hn S sub (Finset.card_pos.mp (by omega)) dom under with h|h
  · exact Or.inl (h.2 sz).1
  · exact Or.inr h
end Domination2092
end

attribute [-instance] SimpleGraph.instDecidableRelAdjBetweenOfDecidablePredMemSet in
open scoped Classical in
theorem two_immune_sparse_graph_has_large_noncubic_domination_number_or_seven_vertex_attachment {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V) (S : Finset V)
    (high : ∀ v∈S, G.degree v≠3)
    (dom : ∀ v, G.degree v≠3 → v∉S → ∃ w∈S, G.Adj v w) (non : S.Nonempty)
    (under : 7*G.edgeFinset.card<15*(Fintype.card V-1)) :
    (6*(Fintype.card V-S.card)+22+154*(G.between (S : Set V) (S : Set V)).edgeFinset.card+
      63*((∑ i∈S,(G.neighborFinset i ∩ (Finset.univ.filter (fun v => G.degree v=3))).card)-
        (S.biUnion (fun i => G.neighborFinset i ∩ (Finset.univ.filter (fun v => G.degree v=3)))).card) ≤ 330*(S.card-1) ∧
      (S.card=2 → Fintype.card V≤51 ∧ (0<(G.between (S : Set V) (S : Set V)).edgeFinset.card → Fintype.card V≤24))) ∨
    ∃ (C U : Finset V) (p : V), p∈S ∧ (∀ i∈C,i∉S ∧ G.degree i≠3) ∧ (∀ i∈U,G.degree i=3) ∧
      C.card=3 ∧ U.card=4 ∧ (∀ i∈C,G.neighborFinset i=insert p U) ∧ (∀ i∈U,G.neighborFinset i=C) := by
  classical
  have sub : S⊆(Domination2092.cubes G)ᶜ := fun v hv =>
    Finset.mem_compl.mpr (fun c => high v hv (Domination2092.mem_cubes.mp c))
  have reach (v : V) (vx : v∈Domination2092.out G S) : (Domination2092.near G v S).Nonempty := by
    obtain ⟨vc,vs⟩ := Domination2092.mem_out.mp vx
    obtain ⟨w,ws,adj⟩ := dom v (fun z => vc (Domination2092.mem_cubes.mpr z)) vs
    exact ⟨w,Domination2092.mem_near.mpr ⟨adj,ws⟩⟩
  rcases Domination2092.kernel_general G imm hn S sub non reach under with bound|⟨C,U,p,ps,cx,us,cs,sz,rows,leaf⟩
  · exact Or.inl bound
  right
  refine ⟨C,U,p,ps,?_,fun i hi => Domination2092.mem_cubes.mp (us hi),cs,sz,rows,leaf⟩
  intro i hi
  obtain ⟨ic,is'⟩ := Domination2092.mem_out.mp (cx hi)
  exact ⟨is',fun h => ic (Domination2092.mem_cubes.mpr h)⟩
