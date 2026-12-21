import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEpmmsGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# epmms_allocation_of_acceptance

Topic: fair_division   Node: f82c1741c6ff

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

If each agent's allocated bundle belongs to a complete partition into n bundles and is satisfactory toward every part in that agent's witness partition, the allocation is exact EPMMS.
-/

open E3130 Finset

theorem epmms_allocation_of_acceptance {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (σ : Fin m → Fin n) (h : ∀ i, takes u i (bundle_of σ i)) :
    is_alpha_epmms_goods 1 u σ := by
  classical
  intro i
  obtain ⟨x,hx,a,ha,h⟩ := h i
  let e : Fin (n-1) ≃ {j : Fin n // j ≠ a} := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_subtype_compl (fun j => j=a),Fintype.card_subtype_eq,
      Fintype.card_fin])
  refine ⟨fun j => x (e j).val,?_,?_,?_⟩
  · intro j k ne
    exact hx.1 _ _ (fun g => ne (e.injective (Subtype.ext g)))
  · ext g
    constructor
    · intro w
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp w
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      rw [← ha]
      exact fun hg => disjoint_left.mp (hx.1 _ _ (e j).property) hj hg
    · intro w
      obtain ⟨b,_,hb⟩ := mem_biUnion.mp (show g ∈ univ.biUnion x by rw [hx.2];simp)
      have ba : b ≠ a := by
        rintro rfl
        exact (mem_sdiff.mp w).2 (ha ▸ hb)
      exact mem_biUnion.mpr ⟨e.symm ⟨b,ba⟩,mem_univ _,by simpa using hb⟩
  · intro j
    rw [one_mul]
    exact h _
