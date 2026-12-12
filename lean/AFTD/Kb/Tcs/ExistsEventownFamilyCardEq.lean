import AFTD.Prelude
import AFTD.Kb.Tcs.ExistsDisjointPairs
import AFTD.Kb.Tcs.BiUnionInterBiUnionOfPairwiseDisjoint
import AFTD.Kb.Tcs.CardBiUnionOfPairwiseDisjointTwo

/-!
# exists_eventown_family_card_eq

Topic: combinatorics   Node: 66cfa8ee4d63

Provenance: formalization of a published result. Source: arXiv:2612.16887 Section 1, paragraph 1

For every finite set X, there exists a family F of subsets of X such that every member of F is a subset of X, the intersection cardinality |A ∩ B| is even for all A, B ∈ F, and |F| = 2^{\lfloor |X| / 2 \rfloor}.
-/

/-- For every finite set X, there exists an Eventown family of subsets of X with cardinality 2^(|X|/2). -/
theorem exists_eventown_family_card_eq {α : Type*} [DecidableEq α] (X : Finset α) :
    ∃ F : Finset (Finset α), (∀ A ∈ F, A ⊆ X) ∧
      (∀ A ∈ F, ∀ B ∈ F, Even ((A ∩ B).card)) ∧
      F.card = 2 ^ (X.card / 2) := by
  obtain ⟨P, hPX, hPcard, hPdisj⟩ := exists_disjoint_pairs X
  have hPne : ∀ i : Fin (X.card / 2), (P i).Nonempty := by
    intro i
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hc := hPcard i
    rw [he, Finset.card_empty] at hc
    contradiction
  have hinj : Function.Injective (fun I : Finset (Fin (X.card / 2)) => I.biUnion P) := by
    intro I J hIJ
    dsimp at hIJ
    ext i
    have step : ∀ (A B : Finset (Fin (X.card / 2))), A.biUnion P = B.biUnion P → ∀ k ∈ A, k ∈ B := by
      intro A B hAB k hk
      obtain ⟨x, hx⟩ := hPne k
      have hxAB : x ∈ B.biUnion P := by
        rw [← hAB]
        exact Finset.mem_biUnion.mpr ⟨k, hk, hx⟩
      obtain ⟨j, hj, hjx⟩ := Finset.mem_biUnion.mp hxAB
      by_cases hkj : k = j
      · rwa [hkj]
      · exfalso
        exact Finset.disjoint_left.mp (hPdisj k j hkj) hx hjx
    exact ⟨step I J hIJ i, step J I hIJ.symm i⟩
  let F : Finset (Finset α) := ((Finset.univ : Finset (Fin (X.card / 2))).powerset).image (fun I => I.biUnion P)
  use F
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hA
    intro x hx
    obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hx
    exact hPX i hxi
  · intro A hA B hB
    obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨J, -, rfl⟩ := Finset.mem_image.mp hB
    rw [biUnion_inter_biUnion_of_pairwise_disjoint P hPdisj I J]
    rw [card_biUnion_of_pairwise_disjoint_two P hPdisj hPcard (I ∩ J)]
    exact even_two_mul (I ∩ J).card
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
