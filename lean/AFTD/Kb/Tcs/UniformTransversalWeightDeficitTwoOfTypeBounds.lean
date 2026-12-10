import AFTD.Prelude
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformTransversalWeightDisjointUnion

/-!
# uniform_transversal_weight_deficit_two_of_type_bounds

Topic: combinatorics   Node: 2b1876f1981e

Provenance: helper lemma. Assembly of the lower bound in arXiv:2612.00371v1, Theorem 7.11 / Corollary 7.5, for uniform_transversal_deficit_two_variational_reduction and uniform_transversal_weight_deficit_two: once the four type lemmas are proved, both follow by one application.

Conditional assembly of the deficit-two weight bound. Let m, s be positive, V a finite type and A an indexed family of m subsets of V of size s (repetitions allowed) whose deficit m minus the transversal number of the set H of distinct lists equals two. Assume, for finite families over V: the structure statement (every family of nonempty lists of deficit at most two has type C, T, S or D, as in finset_transversal_deficit_le_two_structure), the weight bound (1−exp(−1))² for s-uniform families of type C (two centres over a disjoint family), of type T (a centre and a triangle without common colour over disjoint leaves) and of type S with deficit at most two (at most five lists plus isolated lists), and the bound 1−exp(−1) for s-uniform families of deficit at most one. Then the minimal-transversal weight of H at normalization s is at least (1−exp(−1))².
-/

theorem uniform_transversal_weight_deficit_two_of_type_bounds
    {V : Type*} [Fintype V] [DecidableEq V]
    (m s : ℕ) (hm : 0 < m) (hs : 0 < s) (A : Fin m → Finset V)
    (hu : ∀ i, (A i).card = s)
    (hδ : m - finset_transversal_number (Finset.univ.image A) = 2)
    (hstruct : ∀ H : Finset (Finset V), (∀ E ∈ H, E.Nonempty) →
      H.card - finset_transversal_number H ≤ 2 →
      (∃ A ∈ H, ∃ D ∈ H, A ≠ D ∧
          ((H \ {A, D} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id) ∨
      (∃ A ∈ H, ∃ T1 ∈ H, ∃ T2 ∈ H, ∃ T3 ∈ H,
          A ≠ T1 ∧ A ≠ T2 ∧ A ≠ T3 ∧ T1 ≠ T2 ∧ T1 ≠ T3 ∧ T2 ≠ T3 ∧ T1 ∩ T2 ∩ T3 = ∅ ∧
          ((H \ {A, T1, T2, T3} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id ∧
          ∀ B ∈ H \ {A, T1, T2, T3}, Disjoint B T1 ∧ Disjoint B T2 ∧ Disjoint B T3) ∨
      (∃ K ⊆ H, K.card ≤ 5 ∧
          ((H \ K : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id ∧
          ∀ B ∈ H \ K, ∀ E ∈ K, Disjoint B E) ∨
      (∃ F G : Finset (Finset V), H = F ∪ G ∧ (∀ A ∈ F, ∀ B ∈ G, Disjoint A B) ∧
          F.card - finset_transversal_number F ≤ 1 ∧
          G.card - finset_transversal_number G ≤ 1))
    (hC : ∀ H : Finset (Finset V), (∀ E ∈ H, E.card = s) → ∀ A D : Finset V, A ∈ H → D ∈ H →
      A ≠ D → ((H \ {A, D} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id →
      (1 - Real.exp (-1)) ^ 2 ≤ uniform_minimal_transversal_weight s H)
    (hT : ∀ H : Finset (Finset V), (∀ E ∈ H, E.card = s) → ∀ A T1 T2 T3 : Finset V,
      A ∈ H → T1 ∈ H → T2 ∈ H → T3 ∈ H →
      A ≠ T1 → A ≠ T2 → A ≠ T3 → T1 ≠ T2 → T1 ≠ T3 → T2 ≠ T3 → T1 ∩ T2 ∩ T3 = ∅ →
      ((H \ {A, T1, T2, T3} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id →
      (∀ B ∈ H \ {A, T1, T2, T3}, Disjoint B T1 ∧ Disjoint B T2 ∧ Disjoint B T3) →
      (1 - Real.exp (-1)) ^ 2 ≤ uniform_minimal_transversal_weight s H)
    (hS : ∀ H : Finset (Finset V), (∀ E ∈ H, E.card = s) → ∀ K : Finset (Finset V), K ⊆ H →
      K.card ≤ 5 → ((H \ K : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id →
      (∀ B ∈ H \ K, ∀ E ∈ K, Disjoint B E) →
      H.card - finset_transversal_number H ≤ 2 →
      (1 - Real.exp (-1)) ^ 2 ≤ uniform_minimal_transversal_weight s H)
    (hone : ∀ H : Finset (Finset V), (∀ E ∈ H, E.card = s) →
      H.card - finset_transversal_number H ≤ 1 →
      1 - Real.exp (-1) ≤ uniform_minimal_transversal_weight s H) :
    (1 - Real.exp (-1)) ^ 2 ≤ uniform_minimal_transversal_weight s (Finset.univ.image A) := by
  classical
  have huH : ∀ E ∈ Finset.univ.image A, E.card = s := by
    intro E hE
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hE
    exact hu i
  have hneH : ∀ E ∈ Finset.univ.image A, E.Nonempty := by
    intro E hE
    exact Finset.card_pos.1 (by rw [huH E hE]; exact hs)
  have hcard : (Finset.univ.image A).card ≤ m := by
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := A))
  have hδH : (Finset.univ.image A).card - finset_transversal_number (Finset.univ.image A) ≤ 2 := by
    omega
  rcases hstruct _ hneH hδH with
    ⟨A', hA', D, hD, hAD, hdis⟩ |
    ⟨A', hA', T1, h1, T2, h2, T3, h3, hA1, hA2, hA3, h12, h13, h23, hcom, hdis, hleaf⟩ |
    ⟨K, hK, hKc, hdis, hiso⟩ | ⟨F, G, hFG, hdisj, hF, hG⟩
  · exact hC _ huH A' D hA' hD hAD hdis
  · exact hT _ huH A' T1 T2 T3 hA' h1 h2 h3 hA1 hA2 hA3 h12 h13 h23 hcom hdis hleaf
  · exact hS _ huH K hK hKc hdis hiso hδH
  · rw [hFG, uniform_transversal_weight_disjoint_union F G (by rw [← hFG]; exact hneH) hdisj s]
    have hp : (0:ℝ) ≤ 1 - Real.exp (-1) := by
      have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      linarith
    have hWF := hone F (fun E hE => huH E (by rw [hFG]; exact Finset.mem_union_left _ hE)) hF
    have hWG := hone G (fun E hE => huH E (by rw [hFG]; exact Finset.mem_union_right _ hE)) hG
    rw [pow_two]
    exact mul_le_mul hWF hWG hp (le_trans hp hWF)
