import AFTD.Prelude

/-!
# balanced_chain_vc_growth

Topic: combinatorics   Node: 7ca242f8e97d

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

The number of traces of a family of VC dimension at most r on A is at most (|A|+1)^r.
-/

open Finset in
theorem balanced_chain_vc_growth {n r : ℕ} (F : Finset (Finset (Fin n))) (hr : F.vcDim ≤ r)
    (A : Finset (Fin n)) : (F.image (fun S => S ∩ A)).card ≤ (A.card+1)^r := by
  let T := F.image (fun S => S ∩ A)
  have bound : T.shatterer ⊆ (range (r+1)).biUnion (fun i => A.powersetCard i) := by
    intro s hs
    have h := mem_shatterer.mp hs
    obtain ⟨u,hu,su⟩ := h.exists_superset
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    have sa : s ⊆ A := su.trans inter_subset_right
    have fs : F.Shatters s := by
      intro t ht
      obtain ⟨u,hu,eq⟩ := h ht
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
      rw [inter_comm w A, ← inter_assoc, inter_eq_left.mpr sa] at eq
      exact ⟨w,hw,eq⟩
    exact mem_biUnion.mpr ⟨s.card,mem_range.mpr (Nat.lt_succ_of_le
      (fs.card_le_vcDim.trans hr)),mem_powersetCard.mpr ⟨sa,rfl⟩⟩
  apply (card_le_card_shatterer T).trans
  apply (card_le_card bound).trans
  apply card_biUnion_le.trans
  rw [add_pow]
  apply sum_le_sum
  intro i hi
  rw [card_powersetCard,one_pow,mul_one]
  exact (Nat.choose_le_pow _ _).trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos
    (Nat.le_of_lt_succ (mem_range.mp hi))))
