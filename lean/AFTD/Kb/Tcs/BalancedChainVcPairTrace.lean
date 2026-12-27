import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainVcGrowth

/-!
# balanced_chain_vc_pair_trace

Topic: combinatorics   Node: 393a55850d6c

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

In a family of VC dimension at most r the sets separating the endpoints of ordered pairs induce at most (2w+1)^r patterns on any word of w pairs.
-/

open Finset in
theorem balanced_chain_vc_pair_trace {n r w : ℕ} {β : Type} [Fintype β] [DecidableEq β]
    (F : Finset (Finset (Fin n))) (hr : F.vcDim ≤ r)
    (f g : β → Fin n) (x : Fin w → β) :
    ((F.image (fun S => univ.filter (fun q => ¬ (f q ∈ S ↔ g q ∈ S)))).image
      (fun A => univ.filter (fun i => x i ∈ A))).card ≤ (2*w+1)^r := by
  let D := univ.image (fun i => f (x i)) ∪ univ.image (fun i => g (x i))
  have size : D.card ≤ 2*w := by
    exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
      (by simp [two_mul]))
  let T := F.image (fun S => S ∩ D)
  let p := fun S : Finset (Fin n) => univ.filter (fun i => ¬ (f (x i) ∈ S ↔ g (x i) ∈ S))
  apply le_trans _ (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) r)
  apply le_trans _ (balanced_chain_vc_growth F hr D)
  apply le_trans _ (show (T.image p).card ≤ T.card from card_image_le)
  apply card_le_card
  intro Y hy
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hy
  obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
  refine mem_image.mpr ⟨S ∩ D,mem_image_of_mem _ hs,?_⟩
  ext i
  have fi : f (x i) ∈ D := mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  have gi : g (x i) ∈ D := mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  simp [p,fi,gi]
