import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.GraphIsDCut

/-!
# two_immune_min_degree_ge_three

Topic: graphs   Node: 2b1e2748eefd

Provenance: helper lemma. step towards op_2092_two_immune_min_edges

In a 2-immune simple graph on at least 2 vertices every vertex has degree at least 3: a vertex of degree at most 2 is by itself a 2-cut.
-/

open Finset
open scoped Classical
namespace ImmuneShore2092
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem small_side {S : Finset V} (hS : S.Nonempty) (hn : S.card < Fintype.card V)
    (inside : ∀ u ∈ S, G.degree u ≤ (G.neighborFinset u ∩ S).card + 2)
    (outside : ∀ v ∉ S, (G.neighborFinset v ∩ S).card ≤ 2) : graph_is_d_cut G 2 S := by
  have hC := Finset.card_add_card_compl S
  refine ⟨hS, Finset.card_pos.mp (by omega), ?_, fun u hu => outside u (Finset.mem_compl.mp hu)⟩
  intro u hu
  have h := inside u hu
  have e := Finset.card_sdiff_add_card_inter (G.neighborFinset u) S
  rw [G.card_neighborFinset_eq_degree] at e
  omega

theorem star {v : V} {S : Finset V} (hn : 4 ≤ Fintype.card V)
    (hs : S.card ≤ 2) (hv : G.degree v ≤ S.card + 2)
    (sadj : ∀ x ∈ S, G.Adj v x) (low : ∀ x ∈ S, G.degree x ≤ 3)
    (sep : ∀ w x, G.Adj v w → x ∈ S → ¬ G.Adj w x) :
    graph_is_d_cut G 2 (insert v S) := by
  have hnot : v ∉ S := fun h => (sadj v h).ne rfl
  apply small_side G (Finset.insert_nonempty _ _)
  · rw [Finset.card_insert_of_notMem hnot]; omega
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · have sub : S ⊆ G.neighborFinset u ∩ insert u S :=
        fun x hx => Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (sadj x hx), Finset.mem_insert_of_mem hx⟩
      have := Finset.card_le_card sub
      omega
    · have hpos : (G.neighborFinset u ∩ insert v S).Nonempty :=
        ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (sadj u hu').symm, Finset.mem_insert_self _ _⟩⟩
      have := Finset.card_pos.mpr hpos
      have := low u hu'
      omega
  · intro w _
    by_cases h : G.Adj v w
    · have sub : G.neighborFinset w ∩ insert v S ⊆ {v} := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hx,hin⟩
        rcases Finset.mem_insert.mp hin with rfl | hxs
        · simp
        · exact False.elim (sep w x h hxs ((G.mem_neighborFinset _ _).mp hx))
      have := Finset.card_le_card sub
      simpa using this.trans (show ({v}:Finset V).card ≤ 2 by simp)
    · have sub : G.neighborFinset w ∩ insert v S ⊆ S := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hx,hin⟩
        rcases Finset.mem_insert.mp hin with rfl | hxs
        · exact False.elim (h ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx).1).symm)
        · exact hxs
      exact (Finset.card_le_card sub).trans hs
end ImmuneShore2092

open scoped Classical in
/-- 2-immune graphs on at least two vertices have minimum degree at least 3. -/
theorem two_immune_min_degree_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : graph_is_d_immune G 2) (h2 : 2 ≤ Fintype.card V) (v : V) :
    3 ≤ G.degree v := by
  classical
  by_contra! low
  apply hG
  refine ⟨{v}, ImmuneShore2092.small_side G (Finset.singleton_nonempty _) (by simpa) ?_ ?_⟩
  · intro u hu
    have : u = v := by simpa using hu
    subst u; omega
  · intro u _
    exact (Finset.card_le_card Finset.inter_subset_right).trans (show ({v}:Finset V).card ≤ 2 by simp)
