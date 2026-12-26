import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2TileIndexHitDef
import AFTD.Kb.Tcs.Ks2TileColoring
import AFTD.Kb.Tcs.Ks2AnchorWire
import AFTD.Kb.Tcs.Ks2AnchorCodeEquivalence

/-!
# ks2_tile_index_graph

Topic: np_completeness   Node: a652476a8bb3

Provenance: helper lemma. Helper for OP-2182, arXiv:2611.27740, Section 4. Direct finite tableau construction from the knowledge base definition of nondeterministic polynomial time.

For a nonempty tile alphabet the numerical incidence family has sizes between two and the tile bound, degrees at most that bound, and admits a proper Boolean coloring exactly when the tile instance is satisfiable.
-/

open Finset

theorem ks2_tile_transport {V E V' E' : Type} (A : E → Finset V) (B : E' → Finset V')
    (row : E ≃ E') (col : V ≃ V') (hit : ∀ i j, j ∈ A i ↔ col j ∈ B (row i)) :
    ksaColor A ↔ ksaColor B := by
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g ∘ col.symm,?_⟩
    rintro i ⟨b,h⟩
    apply hg (row.symm i)
    refine ⟨b,?_⟩
    intro j hj
    have hc := (hit _ _).mp hj
    rw [Equiv.apply_symm_apply] at hc
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using h _ hc
  · rintro ⟨g,hg⟩
    refine ⟨g ∘ col,?_⟩
    rintro i ⟨b,h⟩
    apply hg (row i)
    refine ⟨b,?_⟩
    intro j hj
    have hc : col.symm j ∈ A i := (hit _ _).mpr (by simpa only [Equiv.apply_symm_apply] using hj)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h _ hc

theorem ks2_tile_index_graph (n w : ℕ) {q : ℕ} (hq : 0 < q) (allow : ℕ → Fin q → Prop)
    (ok : Bool → ℕ → Fin q → Fin q → Prop) :
    let H := ksaGraph (n*Fintype.card (ks2_tile_vertex q)) (n*Fintype.card (ks2_tile_label q))
      (ks2_tile_index_hit n w allow ok)
    2 ≤ ks2_tile_bound q ∧ ksaGood H (ks2_tile_bound q) ∧
      (ksaColor H ↔ ks2_tile_sat n w allow ok) := by
  intro H
  let G := ks2_tile_edge n w allow ok
  let row := (ks2_site_order n (ks2_tile_label q)).symm
  let col := (ks2_site_order n (ks2_tile_vertex q)).symm
  have mem (i : Fin (n*Fintype.card (ks2_tile_label q)))
      (j : Fin (n*Fintype.card (ks2_tile_vertex q))) :
      j ∈ H i ↔ col j ∈ G (row i) := by
    simp only [H,ksaGraph,mem_filter,mem_univ,true_and]
    exact ks2_tile_index_hit_iff n w allow ok i j
  have card (i : Fin (n*Fintype.card (ks2_tile_label q))) :
      (H i).card = (G (row i)).card := Finset.card_equiv col (mem i)
  refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
  · have hp : 0 < Fintype.card (ks2_tile_vertex q) := Fintype.card_pos
    unfold ks2_tile_bound
    omega
  · intro i
    rw [card]
    exact ks2_tile_lower hq (row i)
  · intro i
    rw [card]
    exact ks2_tile_upper (row i)
  · intro j
    have hd : (univ.filter (fun i => j ∈ H i)).card =
        (univ.filter (fun e => col j ∈ G e)).card := by
      apply Finset.card_equiv row
      intro i
      simp only [mem_filter,mem_univ,true_and,mem]
    rw [hd]
    exact ks2_tile_degree (col j)
  · exact (ks2_tile_transport H G row col mem).trans ks2_tile_coloring.symm
