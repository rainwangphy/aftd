import AFTD.Prelude

/-!
# boxProd_edge_rank

Topic: graphs   Node: 3eb2623195ad

Provenance: helper lemma. step towards hasAltitudeAtMost_boxProd

The lexicographic edge rank of the Cartesian product G □ H built from edge orderings σ_G of G and σ_H of H: a G-fiber edge s((a₁,b),(a₂,b)) gets rank σ_G(a₁a₂)·(|W|+1) + idx(b), an H-fiber edge s((a,b₁),(a,b₂)) gets rank |E(G)|·(|W|+1) + σ_H(b₁b₂)·(|V|+1) + idx(a).
-/

open scoped Classical in
/-- Lexicographic ℕ-valued rank on the edges of G □ H: all G-fiber edges rank below all H-fiber edges. -/
noncomputable def boxProd_edge_rank {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [Fintype G.edgeSet] [Fintype H.edgeSet]
    (σG : G.edgeSet ≃ Fin (Fintype.card G.edgeSet))
    (σH : H.edgeSet ≃ Fin (Fintype.card H.edgeSet)) :
    (G □ H).edgeSet → ℕ := fun e =>
    Sym2.lift ⟨fun x y : V × W =>
      if hxy : x.2 = y.2 then
        (if hG : G.Adj x.1 y.1 then
          (σG ⟨s(x.1, y.1), hG⟩).val * (Fintype.card W + 1) + (Fintype.equivFin W x.2).val
        else 0)
      else
        (if hH : H.Adj x.2 y.2 then
          Fintype.card G.edgeSet * (Fintype.card W + 1)
          + (σH ⟨s(x.2, y.2), hH⟩).val * (Fintype.card V + 1)
          + (if x.1 = y.1 then (Fintype.equivFin V x.1).val else 0)
        else 0),
      by
        intro x y
        dsimp only
        by_cases h : x.2 = y.2
        · have h' : y.2 = x.2 := h.symm
          rw [dif_pos h, dif_pos h']
          by_cases hg : G.Adj x.1 y.1
          · have hg' : G.Adj y.1 x.1 := hg.symm
            rw [dif_pos hg, dif_pos hg']
            have he : (⟨s(x.1, y.1), hg⟩ : G.edgeSet) = ⟨s(y.1, x.1), hg'⟩ :=
              Subtype.ext Sym2.eq_swap
            rw [he, h]
          · have hg' : ¬ G.Adj y.1 x.1 := fun hc => hg hc.symm
            rw [dif_neg hg, dif_neg hg']
        · have h' : ¬ y.2 = x.2 := fun hc => h hc.symm
          rw [dif_neg h, dif_neg h']
          by_cases hh : H.Adj x.2 y.2
          · have hh' : H.Adj y.2 x.2 := hh.symm
            rw [dif_pos hh, dif_pos hh']
            have he : (⟨s(x.2, y.2), hh⟩ : H.edgeSet) = ⟨s(y.2, x.2), hh'⟩ :=
              Subtype.ext Sym2.eq_swap
            have hab : (if x.1 = y.1 then (Fintype.equivFin V x.1).val else 0)
                = (if y.1 = x.1 then (Fintype.equivFin V y.1).val else 0) := by
              by_cases hxy : x.1 = y.1
              · rw [if_pos hxy, if_pos hxy.symm, hxy]
              · rw [if_neg hxy, if_neg (fun hc : y.1 = x.1 => hxy hc.symm)]
            rw [he, hab]
          · have hh' : ¬ H.Adj y.2 x.2 := fun hc => hh hc.symm
            rw [dif_neg hh, dif_neg hh']
      ⟩ e.1
