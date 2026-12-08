import AFTD.Prelude

/-!
# difference_set_sumset_shift_cancel

Topic: combinatorics   Node: 740606904ec2

Provenance: helper lemma. arXiv:2612.07668 Theorem 11

In an additive commutative group A with decidable equality, for any finite subset S of A, elements M, z in A, and integer s, if the image of S under x ↦ s • x + s • M equals the image of S under x ↦ x + M + z, and the image of S under x ↦ s • x + 2 • (s • M) equals the image of S under x ↦ x + 2 • M + z, then the image of S under x ↦ x + (s - 1) • M equals S.
-/

/-- In an additive abelian group, if shifts of s • S at offsets s • M and 2 • (s • M) match shifts of S + z at offsets M and 2 • M, then S is invariant under shift by (s - 1) • M. -/
theorem difference_set_sumset_shift_cancel
    {A : Type*} [AddCommGroup A] [DecidableEq A]
    (S : Finset A) (M z : A) (s : ℤ)
    (h1 : S.image (fun x => s • x + s • M) = S.image (fun x => x + M + z))
    (h2 : S.image (fun x => s • x + 2 • (s • M)) = S.image (fun x => x + 2 • M + z)) :
    S.image (fun x => x + (s - 1) • M) = S := by
  have hinj : Function.Injective (fun y : A => y + 2 • M + z) := by
    intro a b hab
    dsimp at hab
    exact add_right_cancel (add_right_cancel hab)
  apply Finset.image_injective hinj
  rw [Finset.image_image]
  have hcomp1 : ((fun y : A => y + 2 • M + z) ∘ (fun x => x + (s - 1) • M)) =
      ((fun y => y + s • M) ∘ (fun x => x + M + z)) := by
    funext x
    dsimp
    simp only [sub_smul, one_smul]
    abel
  rw [hcomp1]
  rw [← Finset.image_image]
  rw [← h1]
  rw [Finset.image_image]
  have hcomp2 : ((fun y => y + s • M) ∘ (fun x => s • x + s • M)) =
      (fun x => s • x + 2 • (s • M)) := by
    funext x
    dsimp
    abel
  rw [hcomp2]
  exact h2
