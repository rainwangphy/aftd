import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056HammingPowerFiniteAlphabetReduction
import AFTD.Kb.Tcs.Op1056EdistEqHammingDist
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower

/-!
# op1056_packing_larger_than_cover

Topic: combinatorics   Node: e8a2927a06bb

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Extend the larger packing to a maximal independent set and use the covering property of the smaller packing.

In a mixed Hamming graph, an r-separated and r-dominating code on k words and a second r-separated code on strictly more words imply the r-th graph power is not well-covered. Here r-separated means every pair has distance strictly greater than r.
-/

theorem op1056_packing_larger_than_cover {t r k l : ℕ} (a : Fin t → ℕ) (larger : k < l)
    (C : Fin k → (i : Fin t) → Fin (a i)) (D : Fin l → (i : Fin t) → Fin (a i))
    (sepC : ∀ u v, u ≠ v → r < hammingDist (C u) (C v))
    (cov : ∀ x, ∃ u, hammingDist x (C u) ≤ r)
    (sepD : ∀ u v, u ≠ v → r < hammingDist (D u) (D v)) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) r) := by
  classical
  obtain ⟨S,cardS,maxS⟩ := (op1056_indexed_code_iff_maximal_size t k r a).mp ⟨C,sepC,cov⟩
  let T := Finset.univ.image D
  have inj : Function.Injective D := by
    intro u v h; by_contra ne
    have H := sepD u v ne
    rw [h] at H; simp at H
  have cardT : T.card=l := by simp [T,Finset.card_image_of_injective _ inj]
  have ind : (simple_graph_power (cartesian_product_complete_graphs a) r).IsIndepSet (T : Set _) := by
    intro x hx y hy ne edge
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    have h := edge.2
    rw [op1056_edist_eq_hamming_dist,ENat.natCast_le_natCast] at h
    exact (not_lt_of_ge h) (sepD u v (fun e => ne (congrArg D e)))
  obtain ⟨U,sub,maxU⟩ := Finite.exists_le_maximal (p:=fun X : Finset ((i : Fin t) → Fin (a i)) =>
    (simple_graph_power (cartesian_product_complete_graphs a) r).IsIndepSet (↑X : Set ((i : Fin t) → Fin (a i)))) (a:=T) ind
  intro wc
  have := wc S U maxS maxU
  have := Finset.card_le_card sub
  omega
