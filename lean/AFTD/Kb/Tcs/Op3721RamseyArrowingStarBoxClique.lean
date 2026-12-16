import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphSizeRamseyArrows

/-!
# op_3721_ramsey_arrowing_star_box_clique

Topic: graphs   Node: 0024967b00e1

Provenance: helper lemma. arXiv:2612.20314 Question 20, Ramsey Non-equivalence of Trees

For every integer t ≥ 4, the Cartesian product of the star tree completeBipartiteGraph (Fin 1) (Fin (t - 1)) with the complete graph completeGraph (Fin (t - 1)) arrows the star tree in two colors: every 2-edge-coloring contains a monochromatic copy of completeBipartiteGraph (Fin 1) (Fin (t - 1)).
-/

open SimpleGraph

theorem op_3721_ramsey_arrowing_star_box_clique_star_contained_of_inj_neighbors
    {V α : Type*} [Fintype α] (k : ℕ)
    (B : SimpleGraph V) (c : V) (w : α → V) (hw : Function.Injective w)
    (S : Finset α) (hS_card : k ≤ S.card) (hS_adj : ∀ x ∈ S, B.Adj c (w x)) :
    (completeBipartiteGraph (Fin 1) (Fin k)).IsContained B := by
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.le_card_iff_exists_subset_card.mp hS_card
  let e : Fin k ≃ T := (Finset.equivFinOfCardEq hT_card).symm
  let f : Fin k → V := fun i => w (e i).1
  have hf_adj : ∀ i, B.Adj c (f i) := fun i => hS_adj _ (hT_sub (e i).2)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1 : (e i : α) = e j := hw hij
    have h2 : e i = e j := Subtype.ext h1
    exact e.injective h2
  have h_ne : ∀ i, c ≠ f i := fun i => (hf_adj i).ne
  refine ⟨⟨⟨fun x => match x with
    | Sum.inl _ => c
    | Sum.inr i => f i, ?_⟩, ?_⟩⟩
  · intro x y hxy
    rcases x with ⟨xi⟩ | i <;> rcases y with ⟨yi⟩ | j
    · simp [completeBipartiteGraph] at hxy
    · exact hf_adj j
    · exact (hf_adj i).symm
    · simp [completeBipartiteGraph] at hxy
  · intro x y h
    rcases x with ⟨xi⟩ | i <;> rcases y with ⟨yi⟩ | j
    · congr; exact Subsingleton.elim xi yi
    · exfalso; exact h_ne j h
    · exfalso; exact (h_ne i).symm h
    · congr; exact hf_inj h

theorem op_3721_ramsey_arrowing_star_box_clique_succ (m : ℕ) :
    simple_graph_size_ramsey_arrows
      (completeBipartiteGraph (Fin 1) (Fin (m + 1)) □ SimpleGraph.completeGraph (Fin (m + 1)))
      (completeBipartiteGraph (Fin 1) (Fin (m + 1)))
      (completeBipartiteGraph (Fin 1) (Fin (m + 1))) := by
  intro R hR
  let G := completeBipartiteGraph (Fin 1) (Fin (m + 1)) □ completeGraph (Fin (m + 1))
  let c : (Fin 1 ⊕ Fin (m + 1)) × Fin (m + 1) := (Sum.inl 0, 0)
  let w : Fin (m + 1) ⊕ Fin m → (Fin 1 ⊕ Fin (m + 1)) × Fin (m + 1) :=
    fun x => match x with
    | Sum.inl i => (Sum.inr i, 0)
    | Sum.inr j => (Sum.inl 0, j.succ)
  have hw_inj : Function.Injective w := by
    intro x y h
    rcases x with i | j <;> rcases y with i' | j'
    · simp only [w] at h
      injection h with h1 h2
      injection h1 with h1
      rw [h1]
    · simp only [w] at h
      injection h with h1 h2
      nomatch h1
    · simp only [w] at h
      injection h with h1 h2
      nomatch h1
    · simp only [w] at h
      injection h with h1 h2
      have := Fin.succ_injective _ h2
      rw [this]
  have hw_adj : ∀ x, G.Adj c (w x) := by
    intro x
    rcases x with i | j
    · left
      refine ⟨?_, rfl⟩
      simp [c, w, completeBipartiteGraph]
    · right
      refine ⟨?_, rfl⟩
      simp [c, w, completeGraph]
      exact Fin.succ_ne_zero j |>.symm
  classical
  let p : (Fin (m + 1) ⊕ Fin m) → Prop := fun x => R.Adj c (w x)
  have h_part := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m + 1) ⊕ Fin m))) p
  have h_univ : (Finset.univ : Finset (Fin (m + 1) ⊕ Fin m)).card = 2 * m + 1 := by
    simp [two_mul, add_assoc]
    omega
  rw [h_univ] at h_part
  have h_split : m + 1 ≤ (Finset.filter p Finset.univ).card ∨
                 m + 1 ≤ {a ∈ (Finset.univ : Finset (Fin (m + 1) ⊕ Fin m)) | ¬p a}.card := by
    omega
  rcases h_split with hR_card | hB_card
  · left
    exact op_3721_ramsey_arrowing_star_box_clique_star_contained_of_inj_neighbors
      (m + 1) R c w hw_inj (Finset.filter p Finset.univ) hR_card
      (fun x hx => (Finset.mem_filter.mp hx).2)
  · right
    change (completeBipartiteGraph (Fin 1) (Fin (m + 1))).IsContained (G \ R)
    exact op_3721_ramsey_arrowing_star_box_clique_star_contained_of_inj_neighbors
      (m + 1) (G \ R) c w hw_inj {a ∈ Finset.univ | ¬p a} hB_card
      (fun x hx => by
        have h_not : ¬ p x := (Finset.mem_filter.mp hx).2
        rw [sdiff_adj]
        exact ⟨hw_adj x, h_not⟩)

/-- For every t ≥ 4, the star tree satisfies K_{1, t-1} □ K_{t-1} → (K_{1, t-1})₂. -/
theorem op_3721_ramsey_arrowing_star_box_clique (t : ℕ) (ht : 4 ≤ t) :
    simple_graph_size_ramsey_arrows
      (completeBipartiteGraph (Fin 1) (Fin (t - 1)) □ SimpleGraph.completeGraph (Fin (t - 1)))
      (completeBipartiteGraph (Fin 1) (Fin (t - 1)))
      (completeBipartiteGraph (Fin 1) (Fin (t - 1))) := by
  generalize hk : t - 1 = k
  have hk_succ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rcases hk_succ with ⟨m, rfl⟩
  exact op_3721_ramsey_arrowing_star_box_clique_succ m
