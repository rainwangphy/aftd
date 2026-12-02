import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneMinDegreeGeThree
import AFTD.Kb.Tcs.TwoImmuneEdgeHighDegreeEndpoint
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.GraphHasDCut
import AFTD.Kb.Tcs.GraphIsDImmune

/-!
# two_immune_universal_vertex_criterion

Topic: graphs   Node: 31e68844ba22

Provenance: helper lemma. OP-2092, Question 1 in https://arxiv.org/html/2611.26556v1. Campaign IN-1384.

In a finite graph with at least two vertices and a vertex adjacent to every other vertex, 2-immunity is equivalent to minimum degree at least three and at least one endpoint of each edge having degree at least four.
-/

open Finset
open scoped Classical
noncomputable section
namespace ImmuneDominant2092
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
theorem complement {d : ℕ} {S : Finset V} (c : graph_is_d_cut G d S) : graph_is_d_cut G d Sᶜ := by
  refine ⟨c.2.1,by simpa using c.1,?_,?_⟩
  · intro x hx; have h := c.2.2.2 x hx
    simpa only [Finset.sdiff_eq_inter_compl,compl_compl] using h
  · intro x hx; have h := c.2.2.1 x (by simpa using hx)
    simpa only [← Finset.sdiff_eq_inter_compl] using h

theorem no_small {T : Finset V} (cut : graph_is_d_cut G 2 T)
    (mind : ∀ u, 3 ≤ G.degree u) (ind : ∀ u v, G.Adj u v → 4 ≤ G.degree u ∨ 4 ≤ G.degree v) :
    3 ≤ T.card := by
  by_contra! few
  have low (x : V) (hx : x ∈ T) : G.degree x ≤ 3 := by
    have s : G.neighborFinset x ∩ T ⊆ T.erase x := by
      intro y hy; obtain ⟨yn,yt⟩ := Finset.mem_inter.mp hy
      exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp yn).ne.symm,yt⟩
    have l := Finset.card_le_card s
    rw [Finset.card_erase_of_mem hx] at l
    have e := Finset.card_sdiff_add_card_inter (G.neighborFinset x) T
    rw [G.card_neighborFinset_eq_degree] at e
    have := cut.2.2.1 x hx; omega
  obtain ⟨x,hx⟩ := cut.1
  have e := Finset.card_sdiff_add_card_inter (G.neighborFinset x) T
  rw [G.card_neighborFinset_eq_degree] at e
  have := cut.2.2.1 x hx; have := mind x
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x ∩ T).card)
  obtain ⟨yn,yt⟩ := Finset.mem_inter.mp hy
  have := ind x y ((G.mem_neighborFinset _ _).mp yn)
  have := low x hx; have := low y yt; omega
end ImmuneDominant2092
end

open scoped Classical in
theorem two_immune_universal_vertex_criterion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) (h : V) (hub : ∀ x, x ≠ h → G.Adj h x) :
    graph_is_d_immune G 2 ↔ (∀ u, 3 ≤ G.degree u) ∧
      ∀ u v, G.Adj u v → 4 ≤ G.degree u ∨ 4 ≤ G.degree v := by
  classical
  constructor
  · intro imm; exact ⟨two_immune_min_degree_ge_three G imm hn,fun _ _ uv => two_immune_edge_high_degree_endpoint G imm uv⟩
  · rintro ⟨mind,ind⟩ ⟨S,cut⟩
    have fail (T : Finset V) (c : graph_is_d_cut G 2 T) (outside : h ∉ T) : False := by
      have sub : T ⊆ G.neighborFinset h := by
        intro x hx; exact (G.mem_neighborFinset _ _).mpr (hub x (fun eq => outside (eq ▸ hx)))
      have l := c.2.2.2 h (Finset.mem_compl.mpr outside)
      rw [Finset.inter_eq_right.mpr sub] at l
      have := ImmuneDominant2092.no_small G c mind ind; omega
    by_cases hh : h ∈ S
    · exact fail Sᶜ (ImmuneDominant2092.complement G cut) (by simpa)
    · exact fail S cut hh
