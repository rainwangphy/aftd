import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneDominatingNoncubicCoreEdgeCharge
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices
import AFTD.Kb.Tcs.GraphIsDImmune

/-!
# two_immune_source_bound_when_a_vertex_covers_every_low_charge_center_after_shared_cubic_credit

Topic: graphs   Node: bd5d2f74a517

Provenance: helper lemma. Original proof toward Question 1 of arXiv:2611.26556 (OP-2092).

Let u be a noncubic vertex of a 2-immune finite simple graph of order at least five. For each other noncubic vertex v, add twice its degree, the number of its noncubic neighbors and the number of cubic vertices adjacent to both u and v. If every vertex with sum below fifteen is adjacent to u, then seven times the edge count is at least fifteen times one less than the vertex count.
-/

open Finset
open scoped Classical
noncomputable section
namespace Domination2092
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem mixed_hub_bound (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (u : V) (uh : u∉cubes G) (dom : ∀ v, v∉cubes G → v≠u → 2*G.degree v+(near G v (cubes G)ᶜ).card+(near G v (near G u (cubes G))).card<15 → G.Adj v u) :
    15*(Fintype.card V-1) ≤ 7*G.edgeFinset.card := by
  classical
  let S : Finset V := {u}
  have sub : S ⊆ (cubes G)ᶜ := Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr uh)
  have bound := charge_bound G imm hn S sub (by
    intro v vx
    obtain ⟨vc,vs⟩ := mem_out.mp vx
    by_cases small : 2*G.degree v+(near G v (cubes G)ᶜ).card+(near G v (near G u (cubes G))).card<15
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
      have eqSeen : seen G S=near G u (cubes G) := by simp [seen,S]
      rw [eqSeen]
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

open scoped Classical in
open Domination2092 in
theorem two_immune_source_bound_when_a_vertex_covers_every_low_charge_center_after_shared_cubic_credit {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (u : V) (uh : u∉cubes G) (dom : ∀ v, v∉cubes G → v≠u → 2*G.degree v+(near G v (cubes G)ᶜ).card+(near G v (near G u (cubes G))).card<15 → G.Adj v u) :
    15*(Fintype.card V-1) ≤ 7*G.edgeFinset.card := by
  exact Domination2092.mixed_hub_bound G imm hn u uh dom
