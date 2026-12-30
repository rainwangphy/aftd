import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapDisjointDensity

/-!
# kneser_overlap_nested_density

Topic: combinatorics   Node: e47f11104d93

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Shadow bound in the marked-head reduction.

For a finite set U of natural numbers and natural j≤h≤|U|, let X consist of h-subsets of U and let a finite family Y contain all j-subsets of members of X. Then |X| times binomial(|U|,j) is at most |Y| times binomial(|U|,h).
-/

open Finset in
theorem kneser_overlap_nested_density (U : Finset ℕ) {j h : ℕ}
    (le : j ≤ h) (sz : h ≤ U.card) (X Y : Finset (Finset ℕ))
    (hx : X ⊆ U.powersetCard h)
    (down : ∀ A ∈ X, ∀ T ∈ U.powersetCard j, T ⊆ A → T ∈ Y) :
    X.card * U.card.choose j ≤ Y.card * U.card.choose h := by
  let f (A : Finset ℕ) := U \ A
  have inv (A) (a : A ∈ X) : U \ f A = A := by
    have sub := (mem_powersetCard.mp (hx a)).1
    ext i
    simp only [f,mem_sdiff]
    exact ⟨fun p => by by_contra h; exact p.2 ⟨p.1,h⟩,
      fun h => ⟨sub h,fun q => q.2 h⟩⟩
  have inj : Set.InjOn f X := by
    intro A ha B hb e
    rw [← inv A ha,← inv B hb,e]
  rw [← card_image_of_injOn inj,← Nat.choose_symm sz]
  refine kneser_overlap_disjoint_density U (by omega) _ _ ?_ ?_
  · intro T t
    obtain ⟨A,a,rfl⟩ := mem_image.mp t
    obtain ⟨u,c⟩ := mem_powersetCard.mp (hx a)
    exact mem_powersetCard.mpr ⟨sdiff_subset,by unfold f; rw [card_sdiff_of_subset u,c]⟩
  intro W v T t dj
  obtain ⟨A,a,rfl⟩ := mem_image.mp v
  apply down A a T t
  intro i hi
  by_contra no
  exact disjoint_right.mp dj hi (mem_sdiff.mpr ⟨(mem_powersetCard.mp t).1 hi,no⟩)
