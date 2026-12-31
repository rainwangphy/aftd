import AFTD.Prelude

/-!
# exists_unique_unused_pattern_of_ssubsets_clash_free

Topic: learning   Node: 0dfb8fe34abd

Provenance: helper lemma. arXiv:2612.41877, proof of Corollary 4.2

Let T be a finite set and let r assign a Boolean function to each finite set such that r is clash-free on the proper subsets of T (any two distinct proper subsets S, R of T differ on some element of S ∪ R). Then there exists a unique pattern σ : T → Bool that is not the restriction to T of r S for any proper subset S of T.
-/

/-- A clash-free system on proper subsets of T leaves a unique unused pattern on T. -/
lemma exists_unique_unused_pattern_of_ssubsets_clash_free
    {X : Type*} [DecidableEq X] (T : Finset X)
    (r : Finset X → (X → Bool))
    (h_cf : ∀ S R : Finset X, S ⊂ T → R ⊂ T → S ≠ R → ∃ x ∈ S ∪ R, r S x ≠ r R x) :
    ∃! σ : T → Bool, ∀ S ⊂ T, (fun (x : T) => r S x.val) ≠ σ := by
  open Finset in
  let f : Finset X → (T → Bool) := fun S => fun (x : T) => r S x.val
  let badSet : Finset (T → Bool) := T.ssubsets.image f
  let goodSet : Finset (T → Bool) := Finset.univ \ badSet
  have h_inj : Set.InjOn f (T.ssubsets : Set (Finset X)) := by
    intro S hS R hR h_eq
    rw [Finset.mem_coe, Finset.mem_ssubsets] at hS hR
    by_contra h_ne
    obtain ⟨x, hx, h_neq⟩ := h_cf S R hS hR h_ne
    have hxT : x ∈ T := by
      rw [Finset.mem_union] at hx
      cases hx with
      | inl h => exact hS.subset h
      | inr h => exact hR.subset h
    have h_val := congr_fun h_eq ⟨x, hxT⟩
    dsimp [f] at h_val
    exact h_neq h_val
  have h_card_bad : badSet.card = 2 ^ T.card - 1 := by
    change (T.ssubsets.image f).card = 2 ^ T.card - 1
    rw [card_image_of_injOn h_inj]
    rw [ssubsets, card_erase_of_mem (mem_powerset_self T), card_powerset]
  have h_card_univ : (Finset.univ : Finset (T → Bool)).card = 2 ^ T.card := by
    simp
  have h_card_good : goodSet.card = 1 := by
    change (Finset.univ \ badSet).card = 1
    rw [card_sdiff_of_subset (subset_univ badSet), h_card_univ, h_card_bad]
    have : 1 ≤ 2 ^ T.card := Nat.one_le_two_pow
    omega
  rw [card_eq_one_iff_existsUnique] at h_card_good
  have h_eq (σ : T → Bool) : σ ∈ goodSet ↔ ∀ S ⊂ T, (fun (x : T) => r S x.val) ≠ σ := by
    change σ ∈ Finset.univ \ T.ssubsets.image f ↔ _
    simp [mem_sdiff, mem_image, mem_ssubsets, f]
  have h_goal : (∃! σ : T → Bool, ∀ S ⊂ T, (fun (x : T) => r S x.val) ≠ σ) =
                (∃! σ : T → Bool, σ ∈ goodSet) := by
    congr 1
    ext σ
    exact (h_eq σ).symm
  rw [h_goal]
  exact h_card_good
