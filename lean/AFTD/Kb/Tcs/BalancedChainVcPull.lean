import AFTD.Prelude

/-!
# balanced_chain_vc_pull

Topic: combinatorics   Node: 952ce16ecc9a

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

Restricting a set family along an injection between finite label sets cannot raise its VC dimension.
-/

open Finset in
theorem balanced_chain_vc_pull {n b : ℕ} (F : Finset (Finset (Fin n)))
    (p : Fin b → Fin n) (hp : Function.Injective p) :
    (F.image (fun S => univ.filter (fun i => p i ∈ S))).vcDim ≤ F.vcDim := by
  unfold vcDim
  apply Finset.sup_le
  intro A ha
  have shat : F.Shatters (A.image p) := by
    intro T sub
    let U := A.filter (fun i => p i ∈ T)
    obtain ⟨V,hv,eq⟩ := mem_shatterer.mp ha (show U ⊆ A from filter_subset _ _)
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hv
    refine ⟨S,hs,?_⟩
    ext x
    by_cases hx : x ∈ A.image p
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have z : i ∈ A ∩ univ.filter (fun j => p j ∈ S) ↔ i ∈ U := by rw [eq]
      simp only [U,mem_inter,mem_filter,mem_univ,hi,true_and] at z
      simp only [mem_inter,mem_image_of_mem p hi,true_and,z]
    · exact iff_of_false (fun z => hx (mem_inter.mp z).1) (fun z => hx (sub z))
  exact (card_image_of_injective A hp).symm.le.trans shat.card_le_vcDim
