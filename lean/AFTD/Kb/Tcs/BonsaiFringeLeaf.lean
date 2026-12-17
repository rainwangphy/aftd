import AFTD.Prelude
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiHookTwoSizes

/-!
# bonsai_fringe_leaf

Topic: combinatorics   Node: 26a64c13365c

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Auxiliary step for comparing hook moments by the sizes of omitted descendant subtrees.

Every rooted ancestor order has a vertex with just one inclusive descendant.
-/

theorem bonsai_fringe_leaf {n : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) : 0 < bonsai_fringe_count A 1 := by
  classical
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  let D := bonsai_descendants A
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ (fun y => (D y).card)
    ⟨r, Finset.mem_univ r⟩
  have hsing : D x = {x} := by
    ext y
    rw [Finset.mem_singleton]
    constructor
    · intro hy
      apply bonsai_descendants_injective hA
      exact Finset.eq_of_subset_of_card_le
        (bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp hy)) (hx y (Finset.mem_univ _))
    · rintro rfl
      exact (bonsai_descendants_mem _ _ _).mpr (hA.1 _)
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x,
     show (D x).card = 1 by rw [hsing,Finset.card_singleton]⟩⟩
