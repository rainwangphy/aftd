import AFTD.Prelude
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiHookTwoSizes

/-!
# bonsai_fringe_packing

Topic: combinatorics   Node: e96790a59a42

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Auxiliary step for comparing hook moments by the sizes of omitted descendant subtrees.

The order times the multiplicity of proper descendant subtrees of a given size is less than the number of vertices.
-/

theorem bonsai_fringe_packing {n : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) {k : ℕ} (hk : k < n) :
    k * bonsai_fringe_count A k < n := by
  classical
  let D := bonsai_descendants A
  let U := Finset.univ.filter (fun x => (D x).card = k)
  have mem (x : Fin n) (hx : x ∈ U) : (D x).card = k := (Finset.mem_filter.mp hx).2
  have hd : (U : Set (Fin n)).PairwiseDisjoint D := by
    intro x hx y hy hxy
    by_contra h
    have hc := (mem x hx).trans (mem y hy).symm
    apply hxy
    apply bonsai_descendants_injective hA
    rcases bonsai_descendants_comparable hA h with h|h
    · exact Finset.eq_of_subset_of_card_le h hc.ge
    · exact (Finset.eq_of_subset_of_card_le h hc.le).symm
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  have hne : U.biUnion D ≠ Finset.univ := by
    intro h
    obtain ⟨x,hx,hxr⟩ := Finset.mem_biUnion.mp (show r ∈ U.biUnion D by rw [h]; simp)
    have eq : x = r := hA.2.1 _ _ ((bonsai_descendants_mem _ _ _).mp hxr) (hr x)
    have hu : D r = Finset.univ := by ext v; simp [D,bonsai_descendants_mem,hr]
    have hm := mem x hx
    rw [eq,hu,Finset.card_univ,Fintype.card_fin] at hm
    omega
  have ht := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hne⟩)
  rw [Finset.card_biUnion hd,Finset.sum_congr rfl mem,Finset.sum_const,smul_eq_mul,
    Finset.card_univ,Fintype.card_fin,mul_comm] at ht
  exact ht
