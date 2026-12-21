import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphOddCycleTransversalNumber

/-!
# simple_graph_indep_num_ge_sub_odd_cycle_transversal_number

Topic: graphs   Node: bc3c6e227820

Provenance: helper lemma. arXiv:2612.26071 Theorem 6.1

For every finite graph G, the independence number alpha(G) is at least (|V(G)| - tau_odd(G)) / 2.
-/

private lemma simple_graph_indep_num_ge_sub_odd_cycle_transversal_number_aux
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Set V)
    (h : (G.induce S).IsBipartite) :
    (Nat.card ↥S : ℚ) / 2 ≤ (G.indepNum : ℚ) := by
  classical
  rw [Nat.card_eq_fintype_card]
  obtain ⟨C⟩ := h
  let A : Finset ↥S := Finset.univ.filter (fun v => C v = 0)
  let B : Finset ↥S := Finset.univ.filter (fun v => C v = 1)
  have hAB : A.card + B.card = Fintype.card ↥S := by
    have hd : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hvA hvB
      rw [hvA] at hvB
      exact absurd hvB (by decide)
    have hu : A ∪ B = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, B, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) (C v)
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]
  have hkey : (Fintype.card ↥S : ℚ) / 2 ≤ max (A.card : ℚ) (B.card : ℚ) := by
    have h1 : (Fintype.card ↥S : ℚ) = (A.card : ℚ) + (B.card : ℚ) := by
      exact_mod_cast hAB.symm
    have h2 : (A.card : ℚ) ≤ max (A.card : ℚ) (B.card : ℚ) := le_max_left _ _
    have h3 : (B.card : ℚ) ≤ max (A.card : ℚ) (B.card : ℚ) := le_max_right _ _
    linarith
  have indepA : (G.induce S).IsIndepSet (↑A : Set ↥S) := by
    intro v hv w hw _ hadj
    have hv' : C v = 0 := (Finset.mem_filter.mp hv).2
    have hw' : C w = 0 := (Finset.mem_filter.mp hw).2
    exact C.valid hadj (by rw [hv', hw'])
  have indepB : (G.induce S).IsIndepSet (↑B : Set ↥S) := by
    intro v hv w hw _ hadj
    have hv' : C v = 1 := (Finset.mem_filter.mp hv).2
    have hw' : C w = 1 := (Finset.mem_filter.mp hw).2
    exact C.valid hadj (by rw [hv', hw'])
  have indep_image : ∀ (X : Finset ↥S), (G.induce S).IsIndepSet (↑X : Set ↥S) →
      G.IsIndepSet (↑(X.image Subtype.val) : Set V) := by
    intro X hX a ha b hb hne hadj
    rw [Finset.mem_coe, Finset.mem_image] at ha hb
    obtain ⟨v, hv, rfl⟩ := ha
    obtain ⟨w, hw, rfl⟩ := hb
    have hne' : v ≠ w := fun hvw => hne (by rw [hvw])
    have hadj' : (G.induce S).Adj v w := by
      rw [SimpleGraph.comap_adj]
      exact hadj
    exact hX hv hw hne' hadj'
  have bound : ∀ (X : Finset ↥S), (G.induce S).IsIndepSet (↑X : Set ↥S) →
      (X.card : ℚ) ≤ (G.indepNum : ℚ) := by
    intro X hX
    have h1 : X.card ≤ G.indepNum := by
      rw [← Finset.card_image_of_injective X Subtype.val_injective]
      exact (indep_image X hX).card_le_indepNum
    exact_mod_cast h1
  have hA := bound A indepA
  have hB := bound B indepB
  have hmax : max (A.card : ℚ) (B.card : ℚ) ≤ (G.indepNum : ℚ) := max_le hA hB
  linarith

/-- Lower bound on the independence number from the odd cycle transversal number. -/
theorem simple_graph_indep_num_ge_sub_odd_cycle_transversal_number
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ((Fintype.card V : ℚ) - (simple_graph_odd_cycle_transversal_number G : ℚ)) / 2 ≤ (G.indepNum : ℚ) := by
  classical
  have hne : ({n : ℕ | ∃ T : Finset V, (G.induce (↑T : Set V)ᶜ).IsBipartite ∧ T.card = n}).Nonempty := by
    refine ⟨Fintype.card V, Finset.univ, ?_, Finset.card_univ⟩
    have h1 : ((Finset.univ : Finset V) : Set V)ᶜ = (∅ : Set V) := by simp
    rw [h1]
    exact SimpleGraph.Colorable.of_isEmpty 2
  have hmem : (simple_graph_odd_cycle_transversal_number G) ∈
      {n : ℕ | ∃ T : Finset V, (G.induce (↑T : Set V)ᶜ).IsBipartite ∧ T.card = n} := by
    rw [simple_graph_odd_cycle_transversal_number]
    exact Nat.sInf_mem hne
  obtain ⟨T, hTbip, hTcard⟩ := hmem
  have hcard : Nat.card ↥((↑T : Set V)ᶜ) = Fintype.card V - T.card := by
    rw [Nat.card_eq_fintype_card]
    show Fintype.card {x : V // ¬ x ∈ T} = Fintype.card V - T.card
    rw [Fintype.card_subtype_compl (p := fun v : V => v ∈ T)]
    rw [Fintype.card_coe T]
  have h := simple_graph_indep_num_ge_sub_odd_cycle_transversal_number_aux G ((↑T : Set V)ᶜ) hTbip
  rw [hcard] at h
  have hle : T.card ≤ Fintype.card V := by
    simpa using Finset.card_le_univ T
  rw [Nat.cast_sub hle] at h
  rwa [hTcard] at h
