import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphShatteredByThreeColorings
import AFTD.Kb.Tcs.ExistsDiameterTwoGraphShatteredSet
import AFTD.Kb.Tcs.C

/-!
# exists_diameter_two_graph_shattered_set_fin

Topic: combinatorics   Node: a4da1c44f438

Provenance: formalization of a published result. Source: arXiv:2612.30951 "3-Colorability of Graphs of Diameter 2 in Quasi-Polynomial Time via PAC List Learning", Theorem 4.1

For every positive integer k, there exists a natural number n ≤ 3^(3^k) and a simple graph G on Fin n of extended diameter at most 2 containing a subset X of cardinality k shattered by proper 3-colorings.
-/

open SimpleGraph

lemma exists_diameter_two_graph_shattered_set_fin_ediam_comap_le_two {V W : Type*}
    (e : V ≃ W) (G : SimpleGraph W) (h : G.ediam ≤ 2) : (G.comap e).ediam ≤ 2 := by
  apply ediam_le_of_edist_le
  intro u v
  have hd : G.edist (e u) (e v) ≤ 2 := le_trans G.edist_le_ediam h
  rw [← not_lt] at hd ⊢
  intro hlt
  rw [two_lt_edist_iff] at hlt hd
  apply hd
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    apply hlt.1
    exact e.injective heq
  · intro hadj
    apply hlt.2.1
    exact hadj
  · by_contra hne
    obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hw' : e.symm w ∈ (G.comap e).commonNeighbors u v := by
      simpa [mem_commonNeighbors, comap_adj] using hw
    have hempty := hlt.2.2
    rw [hempty] at hw'
    exact hw'

lemma exists_diameter_two_graph_shattered_set_fin_shattered_comap {V W : Type*}
    (e : V ≃ W) (G : SimpleGraph W) (X : Set W)
    (h : simple_graph_shattered_by_three_colorings G X) :
    simple_graph_shattered_by_three_colorings (G.comap e) (e ⁻¹' X) := by
  intro b
  let b' : ↑X → Fin 3 := fun ⟨w, hw⟩ => b ⟨e.symm w, by simpa using hw⟩
  obtain ⟨c, hc⟩ := h b'
  refine ⟨Coloring.mk (fun v => c (e v)) (fun huv => c.valid (comap_adj.mp huv)), ?_⟩
  rintro ⟨v, hv⟩
  change c (e v) = b ⟨v, hv⟩
  have := hc ⟨e v, hv⟩
  dsimp [b'] at this
  rw [this]
  congr 1
  exact Subtype.ext (e.symm_apply_apply v)

/-- For every positive integer k, there exists an n-vertex graph with n <= 3^(3^k) of extended diameter at most 2 having a proper 3-coloring shattered set of size k. -/
theorem exists_diameter_two_graph_shattered_set_fin (k : ℕ) (hk : 0 < k) :
    ∃ (n : ℕ) (_ : n ≤ 3 ^ (3 ^ k)) (G : SimpleGraph (Fin n)),
      G.ediam ≤ 2 ∧
      ∃ X : Finset (Fin n), X.card = k ∧ simple_graph_shattered_by_three_colorings G (↑X) := by
  obtain ⟨V, hV, G, hcard, hdiam, X, hXcard, hshat⟩ := exists_diameter_two_graph_shattered_set k hk
  let n := Fintype.card V
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin n) := G.comap e
  have hdiam' : G'.ediam ≤ 2 := exists_diameter_two_graph_shattered_set_fin_ediam_comap_le_two e G hdiam
  have hshat' : simple_graph_shattered_by_three_colorings G' (e ⁻¹' X) :=
    exists_diameter_two_graph_shattered_set_fin_shattered_comap e G X hshat
  have hXncard' : (e ⁻¹' X).ncard = k := by
    have : e ⁻¹' X = e.symm '' X := (Equiv.image_eq_preimage_symm e.symm X).symm
    rw [this, Set.ncard_image_of_injective X e.symm.injective, hXcard]
  classical
  let X' : Finset (Fin n) := (e ⁻¹' X).toFinset
  have hX'coe : (X' : Set (Fin n)) = e ⁻¹' X := Set.coe_toFinset (e ⁻¹' X)
  have hX'card : X'.card = k := by
    rw [← Set.ncard_coe_finset, hX'coe, hXncard']
  refine ⟨n, hcard, G', hdiam', X', hX'card, ?_⟩
  rwa [hX'coe]
