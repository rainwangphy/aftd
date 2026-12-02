import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneDominatingNoncubicCoreEdgeCharge
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices

/-!
# two_immune_sharp_bound_when_one_vertex_dominates_low_charge_noncubic_vertices

Topic: graphs   Node: 44e03b00031e

Provenance: helper lemma. Original partial result toward OP-2092, Question 1 of arXiv:2611.26556. Related work on bounded-degree cuts: doi:10.4230/LIPIcs.IPEC.2019.19.

For a finite 2-immune graph of order at least five, the conjectured sharp bound holds if some noncubic vertex is adjacent to every other noncubic vertex v for which twice its degree plus its number of noncubic neighbors is less than fifteen.
-/

open Finset
open scoped Classical
noncomputable section
namespace Domination2092
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem hub_bound (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (u : V) (uh : u∉cubes G) (dom : ∀ v, v∉cubes G → v≠u → G.Adj v u) :
    15*(Fintype.card V-1) ≤ 7*G.edgeFinset.card := by
  classical
  let S : Finset V := {u}
  have sub : S ⊆ (cubes G)ᶜ := Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr uh)
  have bound := dom_bound G imm hn S sub (by
    intro v vx
    obtain ⟨vc,vs⟩ := mem_out.mp vx
    exact ⟨u,mem_near.mpr ⟨dom v vc (by simpa [S] using vs),Finset.mem_singleton_self _⟩⟩)
  have eq : inc G S (cubes G)=(seen G S).card := by simp [inc,seen,S]
  have sz := Finset.card_sdiff_add_card_eq_card sub
  have tot := Finset.card_add_card_compl (cubes G)
  change (out G S).card+S.card=(cubes G)ᶜ.card at sz
  have ss : S.card=1 := Finset.card_singleton _
  have low (i : V) (ii : i∈cubes G) : G.neighborFinset i ⊆ (cubes G)ᶜ := by
    intro j jn; apply Finset.mem_compl.mpr; intro jc
    exact cube_independent G imm ii jc ((G.mem_neighborFinset _ _).mp jn)
  have m := (ImmuneMixed2092.direct_count G (cubes G) low (fun _ hi => mem_cubes.mp hi) imm).2
  change 3*(cubes G).card+inner G (cubes G)ᶜ=G.edgeFinset.card at m
  omega

theorem weak_hub_bound (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (u : V) (uh : u∉cubes G) (dom : ∀ v, v∉cubes G → v≠u → 2*G.degree v+(near G v (cubes G)ᶜ).card<15 → G.Adj v u) :
    15*(Fintype.card V-1) ≤ 7*G.edgeFinset.card := by
  classical
  let S : Finset V := {u}
  have sub : S ⊆ (cubes G)ᶜ := Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr uh)
  have bound := charge_bound G imm hn S sub (by
    intro v vx
    obtain ⟨vc,vs⟩ := mem_out.mp vx
    by_cases small : 2*G.degree v+(near G v (cubes G)ᶜ).card<15
    · exact Or.inl ⟨u,mem_near.mpr ⟨dom v vc (by simpa [S] using vs) small,Finset.mem_singleton_self _⟩⟩
    · by_cases has : (near G v S).Nonempty
      · exact Or.inl has
      right
      have zero := Finset.not_nonempty_iff_eq_empty.mp has
      have split := degree_split G S sub v
      have eq : near G v (cubes G)ᶜ=near G v (out G S) := by
        ext w; simp only [mem_near,mem_out,Finset.mem_compl]
        exact ⟨fun h => ⟨h.1,h.2,fun ws => has ⟨w,mem_near.mpr ⟨h.1,ws⟩⟩⟩,fun h => ⟨h.1,h.2.1⟩⟩
      rw [zero,Finset.card_empty] at split
      rw [eq] at small
      omega)
  have eq : inc G S (cubes G)=(seen G S).card := by simp [inc,seen,S]
  have sz := Finset.card_sdiff_add_card_eq_card sub
  have tot := Finset.card_add_card_compl (cubes G)
  change (out G S).card+S.card=(cubes G)ᶜ.card at sz
  have ss : S.card=1 := Finset.card_singleton _
  have low (i : V) (ii : i∈cubes G) : G.neighborFinset i ⊆ (cubes G)ᶜ := by
    intro j jn; apply Finset.mem_compl.mpr; intro jc
    exact cube_independent G imm ii jc ((G.mem_neighborFinset _ _).mp jn)
  have m := (ImmuneMixed2092.direct_count G (cubes G) low (fun _ hi => mem_cubes.mp hi) imm).2
  change 3*(cubes G).card+inner G (cubes G)ᶜ=G.edgeFinset.card at m
  omega
end Domination2092
end

attribute [-instance] SimpleGraph.instDecidableRelAdjBetweenOfDecidablePredMemSet in
open scoped Classical in
theorem two_immune_sharp_bound_when_one_vertex_dominates_low_charge_noncubic_vertices {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V) (u : V) (uh : G.degree u≠3)
    (dom : ∀ v, G.degree v≠3 → v≠u →
      2*G.degree v+((G.neighborFinset v).filter (fun w => G.degree w≠3)).card < 15 → G.Adj v u) :
    15*(Fintype.card V-1) ≤ 7*G.edgeFinset.card := by
  classical
  apply Domination2092.weak_hub_bound G imm hn u (fun c => uh (Domination2092.mem_cubes.mp c))
  intro v vh vu small
  apply dom v (fun d => vh (Domination2092.mem_cubes.mpr d)) vu
  have eq : (G.neighborFinset v).filter (fun w => G.degree w≠3)=Domination2092.near G v (Domination2092.cubes G)ᶜ := by
    ext w; simp
  rwa [eq]
