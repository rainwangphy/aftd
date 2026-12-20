import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphTriangleCoverNumber

/-!
# complete_four_partite_t_t_t_1_triangle_cover_le

Topic: graphs   Node: 49fcc9456162

Provenance: helper lemma. arXiv:2612.26692 Lemma 2.1

For every natural number t, the triangle cover number of the complete 4-partite graph with part sizes t, t, t, 1 is at most t^2 + t.
-/

theorem complete_four_partite_t_t_t_1_triangle_cover_le_edge_cover_bound
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (F : Finset (Sym2 V))
    (hF : ∀ e ∈ F, e ∈ G.edgeSet)
    (hcov : ∀ s : Finset V, G.IsNClique 3 s → ∃ e ∈ F, ∀ x ∈ e, x ∈ s) :
    simple_graph_triangle_cover_number G ≤ F.card := by
  unfold simple_graph_triangle_cover_number
  exact Nat.sInf_le ⟨F, hF, hcov, rfl⟩

theorem complete_four_partite_t_t_t_1_triangle_cover_le_fin4_pairs
    (P : Finset (Fin 4)) (hP : P.card = 3) :
    ((⟨0, by decide⟩ : Fin 4) ∈ P ∧ (⟨3, by decide⟩ : Fin 4) ∈ P) ∨
    ((⟨1, by decide⟩ : Fin 4) ∈ P ∧ (⟨2, by decide⟩ : Fin 4) ∈ P) := by
  revert P
  decide

/-- The triangle cover number of the complete 4-partite graph K_{t,t,t,1} is at most t^2 + t. -/
theorem complete_four_partite_t_t_t_1_triangle_cover_le (t : ℕ) :
    simple_graph_triangle_cover_number
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 4 => Fin (![t, t, t, 1] i))) ≤ t ^ 2 + t := by
  classical
  let V := (i : Fin 4) × Fin (![t, t, t, 1] i)
  let G : SimpleGraph V := SimpleGraph.completeMultipartiteGraph (fun i : Fin 4 => Fin (![t, t, t, 1] i))
  let e03 : Fin t → Sym2 V := fun x => s(⟨0, x⟩, ⟨3, (0 : Fin 1)⟩)
  let e12 : Fin t × Fin t → Sym2 V := fun p => s(⟨1, p.1⟩, ⟨2, p.2⟩)
  let F : Finset (Sym2 V) := Finset.univ.image e03 ∪ Finset.univ.image e12
  have he03 : Function.Injective e03 := by
    intro x y h
    simp only [e03] at h
    rw [Sym2.eq_iff] at h
    rcases h with h | h
    · exact eq_of_heq (Sigma.mk.inj h.1).2
    · have h1 := h.1
      have : (0 : Fin 4) = 3 := congrArg Sigma.fst h1
      exact absurd this (by decide)
  have he12 : Function.Injective e12 := by
    intro p q h
    simp only [e12] at h
    rw [Sym2.eq_iff] at h
    rcases h with h | h
    · have hp1 : p.1 = q.1 := eq_of_heq (Sigma.mk.inj h.1).2
      have hp2 : p.2 = q.2 := eq_of_heq (Sigma.mk.inj h.2).2
      exact Prod.ext hp1 hp2
    · have h1 := h.1
      have : (1 : Fin 4) = 2 := congrArg Sigma.fst h1
      exact absurd this (by decide)
  have hdisj : Disjoint (Finset.univ.image e03) (Finset.univ.image e12) := by
    rw [Finset.disjoint_left]
    intro e he03 he12
    rw [Finset.mem_image] at he03 he12
    obtain ⟨x, -, rfl⟩ := he03
    obtain ⟨p, -, hp⟩ := he12
    have h : e12 p = e03 x := hp
    simp only [e12, e03] at h
    rw [Sym2.eq_iff] at h
    rcases h with h | h
    · have : (1 : Fin 4) = 0 := congrArg Sigma.fst h.1
      exact absurd this (by decide)
    · have : (1 : Fin 4) = 3 := congrArg Sigma.fst h.1
      exact absurd this (by decide)
  have hFcard : F.card = t ^ 2 + t := by
    simp only [F]
    rw [Finset.card_union_of_disjoint hdisj]
    rw [Finset.card_image_of_injective _ he03, Finset.card_image_of_injective _ he12]
    simp [Fintype.card_fin, Fintype.card_prod]
    ring
  have hF : ∀ e ∈ F, e ∈ G.edgeSet := by
    intro e he
    rw [Finset.mem_union] at he
    rcases he with he | he
    · rw [Finset.mem_image] at he
      obtain ⟨x, -, rfl⟩ := he
      rw [SimpleGraph.mem_edgeSet]
      simp [G, SimpleGraph.completeMultipartiteGraph]
    · rw [Finset.mem_image] at he
      obtain ⟨p, -, rfl⟩ := he
      rw [SimpleGraph.mem_edgeSet]
      simp [G, SimpleGraph.completeMultipartiteGraph]
  have hcov : ∀ s : Finset V, G.IsNClique 3 s → ∃ e ∈ F, ∀ x ∈ e, x ∈ s := by
    intro s hs
    have hcl : G.IsClique (s : Set V) := hs.isClique
    have hinj : Set.InjOn (fun v : V => v.1) (s : Set V) := by
      intro x hx y hy hxy
      by_contra hne
      have hadj : G.Adj x y := hcl hx hy hne
      have : x.1 ≠ y.1 := by
        simpa [G, SimpleGraph.completeMultipartiteGraph] using hadj
      exact this hxy
    let P : Finset (Fin 4) := s.image (fun v : V => v.1)
    have hPcard : P.card = 3 := by
      dsimp [P]
      rw [Finset.card_image_of_injOn hinj, hs.card_eq]
    have hpair := complete_four_partite_t_t_t_1_triangle_cover_le_fin4_pairs P hPcard
    rcases hpair with ⟨h0, h3⟩ | ⟨h1, h2⟩
    · simp only [P, Finset.mem_image] at h0 h3
      obtain ⟨a, ha, ha0⟩ := h0
      obtain ⟨b, hb, hb3⟩ := h3
      rcases a with ⟨ia, xa⟩
      rcases b with ⟨ib, xb⟩
      simp only at ha0 hb3
      have hia : ia = 0 := ha0
      have hib : ib = 3 := hb3
      subst ia
      subst ib
      have hxb : xb = (0 : Fin 1) := Fin.eq_zero xb
      subst xb
      refine ⟨e03 xa, ?_, ?_⟩
      · rw [Finset.mem_union]
        left
        exact Finset.mem_image.mpr ⟨xa, Finset.mem_univ _, rfl⟩
      · intro x hx
        rw [Sym2.mem_iff] at hx
        rcases hx with hx | hx
        · rw [hx]
          exact ha
        · rw [hx]
          exact hb
    · simp only [P, Finset.mem_image] at h1 h2
      obtain ⟨a, ha, ha1⟩ := h1
      obtain ⟨b, hb, hb2⟩ := h2
      rcases a with ⟨ia, xa⟩
      rcases b with ⟨ib, xb⟩
      simp only at ha1 hb2
      have hia : ia = 1 := ha1
      have hib : ib = 2 := hb2
      subst ia
      subst ib
      refine ⟨e12 (xa, xb), ?_, ?_⟩
      · rw [Finset.mem_union]
        right
        exact Finset.mem_image.mpr ⟨(xa, xb), Finset.mem_univ _, rfl⟩
      · intro x hx
        rw [Sym2.mem_iff] at hx
        rcases hx with hx | hx
        · rw [hx]
          exact ha
        · rw [hx]
          exact hb
  have hbound := complete_four_partite_t_t_t_1_triangle_cover_le_edge_cover_bound G F hF hcov
  rw [hFcard] at hbound
  exact hbound
