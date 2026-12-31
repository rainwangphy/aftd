import AFTD.Prelude
import AFTD.Kb.Tcs.OneVertexGluing
import AFTD.Kb.Tcs.SimpleGraphIsDegenerate

/-!
# one_vertex_gluing_not_two_degenerate

Topic: graphs   Node: 9e2d80d70323

Provenance: formalization of a published result. Source: arXiv:2612.43846, Observation 2

If $H$ is a finite simple graph with root vertex $v^*$ such that the degree of $v^*$ is at least 2 and every vertex other than $v^*$ has degree at least 3, then the one-vertex gluing of two copies of $H$ at $v^*$ is not 2-degenerate.
-/

lemma one_vertex_gluing_not_two_degenerate_encard_neighborSet_not_le_two {W : Type*} (G : SimpleGraph W) (x : W)
    (T : Finset W) (hsub : ∀ y ∈ T, G.Adj x y) (hcard : 3 ≤ T.card) :
    ¬ ((G.neighborSet x).encard ≤ 2) := by
  intro hle
  have h_subset : (T : Set W) ⊆ G.neighborSet x := by
    intro y hy
    exact hsub y (Finset.mem_coe.mp hy)
  have h1 : (T : Set W).encard ≤ (G.neighborSet x).encard := Set.encard_le_encard h_subset
  rw [Set.encard_coe_eq_coe_finsetCard] at h1
  have h2 : (T.card : WithTop ℕ) ≤ (2 : ℕ) := h1.trans hle
  have : T.card ≤ 2 := WithTop.coe_le_coe.mp h2
  omega

/-- The one-vertex gluing of two copies of a graph with root degree at least 2 and all other degrees at least 3 is not 2-degenerate. -/
theorem one_vertex_gluing_not_two_degenerate {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v_star : V)
    (hdeg_root : 2 ≤ H.degree v_star)
    (hdeg_other : ∀ v, v ≠ v_star → 3 ≤ H.degree v) :
    ¬ simple_graph_is_degenerate (one_vertex_gluing H v_star) 2 := by
  intro hdeg
  have hne : (Set.univ : Set (V ⊕ {v : V // v ≠ v_star})).Nonempty := ⟨Sum.inl v_star, trivial⟩
  obtain ⟨x, _, hx⟩ := hdeg Set.univ hne
  rw [Set.univ_inter] at hx
  rcases x with u | w
  · by_cases hu : u = v_star
    · rw [hu] at hx
      let N := H.neighborFinset v_star
      let inl_v := fun (v : V) => (Sum.inl v : V ⊕ {v : V // v ≠ v_star})
      let inr_w := fun (x : {u // u ∈ N}) => (Sum.inr ⟨x.1, (H.mem_neighborFinset v_star x.1).mp x.2 |>.ne'⟩ : V ⊕ {v : V // v ≠ v_star})
      let T : Finset (V ⊕ {v : V // v ≠ v_star}) := (N.image inl_v) ∪ (N.attach.image inr_w)
      have hcard : 3 ≤ T.card := by
        dsimp [T]
        have hdeg' : 2 ≤ N.card := by
          change 2 ≤ (H.neighborFinset v_star).card
          rwa [SimpleGraph.card_neighborFinset_eq_degree]
        have hdisj : Disjoint (N.image inl_v) (N.attach.image inr_w) := by
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          rcases Finset.mem_image.mp ha1 with ⟨u0, _, rfl⟩
          rcases Finset.mem_image.mp ha2 with ⟨w0, _, hw'⟩
          nomatch hw'
        have hu_card := Finset.card_union_of_disjoint hdisj
        rw [hu_card]
        have hcard1 : (N.image inl_v).card = N.card :=
          Finset.card_image_of_injective _ (fun _ _ h => Sum.inl_injective h)
        have hcard2 : (N.attach.image inr_w).card = N.card := by
          rw [Finset.card_image_of_injective]
          · exact Finset.card_attach
          · intro ⟨u1, hu1⟩ ⟨u2, hu2⟩ h
            simp only [inr_w, Subtype.mk.injEq, Sum.inr.injEq] at h
            exact Subtype.ext h
        rw [hcard1, hcard2]
        omega
      have hadj : ∀ y ∈ T, (one_vertex_gluing H v_star).Adj (Sum.inl v_star) y := by
        intro y hy
        dsimp [T] at hy
        rw [Finset.mem_union] at hy
        rcases hy with hy1 | hy2
        · rcases Finset.mem_image.mp hy1 with ⟨u0, hu0, rfl⟩
          dsimp [inl_v, one_vertex_gluing]
          exact (H.mem_neighborFinset v_star u0).mp hu0
        · rcases Finset.mem_image.mp hy2 with ⟨⟨u0, hu0⟩, _, rfl⟩
          dsimp [inr_w, one_vertex_gluing]
          exact ⟨rfl, (H.mem_neighborFinset v_star u0).mp hu0⟩
      exact one_vertex_gluing_not_two_degenerate_encard_neighborSet_not_le_two
        (one_vertex_gluing H v_star) (Sum.inl v_star) T hadj hcard hx
    · let inl_v := fun (v : V) => (Sum.inl v : V ⊕ {v : V // v ≠ v_star})
      let T : Finset (V ⊕ {v : V // v ≠ v_star}) := (H.neighborFinset u).image inl_v
      have hcard : 3 ≤ T.card := by
        dsimp [T]
        have hdeg' : 3 ≤ (H.neighborFinset u).card := by
          have := hdeg_other u hu
          rwa [SimpleGraph.card_neighborFinset_eq_degree]
        rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl_injective h)]
        exact hdeg'
      have hadj : ∀ y ∈ T, (one_vertex_gluing H v_star).Adj (Sum.inl u) y := by
        intro y hy
        dsimp [T] at hy
        rcases Finset.mem_image.mp hy with ⟨u0, hu0, rfl⟩
        dsimp [inl_v, one_vertex_gluing]
        exact (H.mem_neighborFinset u u0).mp hu0
      exact one_vertex_gluing_not_two_degenerate_encard_neighborSet_not_le_two
        (one_vertex_gluing H v_star) (Sum.inl u) T hadj hcard hx
  · let f : V → V ⊕ {v : V // v ≠ v_star} := fun y => if h : y = v_star then Sum.inl v_star else Sum.inr ⟨y, h⟩
    have hf_inj : Function.Injective f := by
      intro y1 y2 h
      dsimp [f] at h
      by_cases h1 : y1 = v_star <;> by_cases h2 : y2 = v_star
      · rw [dif_pos h1, dif_pos h2] at h
        exact h1.trans h2.symm
      · rw [dif_pos h1, dif_neg h2] at h
        contradiction
      · rw [dif_neg h1, dif_pos h2] at h
        contradiction
      · rw [dif_neg h1, dif_neg h2] at h
        injection h with h'
        exact Subtype.ext_iff.mp h'
    let T : Finset (V ⊕ {v : V // v ≠ v_star}) := (H.neighborFinset w.1).image f
    have hcard : 3 ≤ T.card := by
      dsimp [T]
      have hdeg' : 3 ≤ (H.neighborFinset w.1).card := by
        have := hdeg_other w.1 w.2
        rwa [SimpleGraph.card_neighborFinset_eq_degree]
      rw [Finset.card_image_of_injective _ hf_inj]
      exact hdeg'
    have hadj : ∀ y ∈ T, (one_vertex_gluing H v_star).Adj (Sum.inr w) y := by
      intro y hy
      dsimp [T] at hy
      rcases Finset.mem_image.mp hy with ⟨y0, hy0, rfl⟩
      have hadj0 : H.Adj w.1 y0 := (H.mem_neighborFinset w.1 y0).mp hy0
      dsimp [f]
      split_ifs with h
      · subst h
        dsimp [one_vertex_gluing]
        exact ⟨rfl, hadj0.symm⟩
      · dsimp [one_vertex_gluing]
        exact hadj0
    exact one_vertex_gluing_not_two_degenerate_encard_neighborSet_not_le_two
      (one_vertex_gluing H v_star) (Sum.inr w) T hadj hcard hx
