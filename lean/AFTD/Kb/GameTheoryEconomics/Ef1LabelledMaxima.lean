import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1EnvelopeTransfer
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers

/-!
# ef1_labelled_maxima

Topic: fair_division   Node: 86cfe01bc8f7

Provenance: helper lemma. For ef1_four_vacancy_second_round, OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves EF1 for three agents. See also the common ranking result https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4560-9/.

Let n observers have real set scores. They agree outside a family D. Each bundle in D has a designated maximizing observer. These labels coincide on D members one deletion apart and differ on disjoint D members. There is a common score such that for any n pairwise disjoint slots one permutation assigns the observers so each inherits every EF1 comparison the common score wins on their slot against any disjoint rival.
-/

namespace EfLabels
open EfVacant EfEnvelope Finset
variable {n m : ℕ}

/-- A label picks a maximizing observer. Only disputed bundles need labels.
Labels agree along a single erasure, and separate disjoint bundles. -/
def Labelled (v : Rows n m) (D : Set (Bag m)) (c : Bag m → Fin n) :=
  (∀ x, x ∉ D → ∀ i j, v i x = v j x) ∧
  (∀ x ∈ D, ∀ i, v i x ≤ v (c x) x) ∧
  (∀ x ∈ D, ∀ y ∈ D, Disjoint x y → c x ≠ c y) ∧
  ∀ x ∈ D, ∀ y ∈ D, Short y x → c x = c y

lemma matchLabels {v : Rows n m} {D : Set (Bag m)} {c : Bag m → Fin n}
    (lab : Labelled v D c) (A : Fin n → Bag m)
    (sep : ∀ j k, j ≠ k → Disjoint (A j) (A k))
    (f : Fin n → Bag m) (sub : ∀ j, Short (f j) (A j)) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, f (p i) ∈ D → i = c (f (p i)) := by
  classical
  let U (j) := univ.filter (fun i : Fin n => f j ∈ D → i = c (f j))
  have mem (i j) : i ∈ U j ↔ (f j ∈ D → i = c (f j)) := by simp [U]
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion U).card := by
    by_cases all : ∀ j ∈ S, f j ∈ D
    · have inj : Set.InjOn (fun j => c (f j)) (S : Set (Fin n)) := by
        intro j hj k hk e
        by_contra ne
        exact lab.2.2.1 _ (all _ hj) _ (all _ hk)
          ((sep j k ne).mono (subshort (sub j)) (subshort (sub k))) e
      have incl : S.image (fun j => c (f j)) ⊆ S.biUnion U := by
        intro i hi
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        exact mem_biUnion.mpr ⟨j,hj,(mem _ _).mpr (fun _ => rfl)⟩
      exact (card_image_of_injOn inj).symm.le.trans (card_le_card incl)
    push Not at all
    obtain ⟨j,hj,h⟩ := all
    exact card_le_card fun i _ => mem_biUnion.mpr
      ⟨j,hj,(mem _ _).mpr (fun e => (h e).elim)⟩
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_exists_injective U).mp hall
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  refine ⟨e.symm,fun i => ?_⟩
  have h : f (e.symm i) ∈ D → e (e.symm i) = c (f (e.symm i)) :=
    (mem _ _).mp (hg (e.symm i))
  rwa [e.apply_symm_apply] at h

end EfLabels

open EfLabels EfEnvelope EfVacant Finset in
theorem ef1_labelled_maxima {n m : ℕ} (v : Rows n m) (D : Set (Bag m)) (c : Bag m → Fin n)
    (lab : Labelled v D c) :
    ∃ w : Bag m → ℝ, ∀ A : Fin n → Bag m,
      (∀ j k, j ≠ k → Disjoint (A j) (A k)) →
      ∃ p : Equiv.Perm (Fin n), ∀ i Y, Disjoint (A (p i)) Y →
        Test w (A (p i)) Y → Test (v i) (A (p i)) Y := by
  classical
  let w (x) := v (c x) x
  have cap (i x) : v i x ≤ w x := by
    by_cases h : x ∈ D
    · exact lab.2.1 x h i
    exact (lab.1 x h i _).le
  have gain (i x) (h : x ∈ D → i = c x) : w x ≤ v i x := by
    by_cases hx : x ∈ D
    · rw [h hx]
    exact (lab.1 x hx _ _).le
  have pick (x : Bag m) : ∃ t, Short t x ∧ ∀ y, Short y x → w y ≤ w t := by
    let C := univ.filter fun y => Short y x
    have cm (y) : y ∈ C ↔ Short y x := by simp [C]
    obtain ⟨t,ht,h⟩ := exists_max_image C w ⟨x,(cm _).mpr (.inl rfl)⟩
    exact ⟨t,(cm _).mp ht,fun y hy => h y ((cm _).mpr hy)⟩
  choose t ht best using pick
  refine ⟨w,fun A sep => ?_⟩
  let f (j) := if A j ∈ D then A j else t (A j)
  have sub (j) : Short (f j) (A j) := by
    dsimp [f]
    split
    · exact .inl rfl
    · exact ht _
  obtain ⟨p,hp⟩ := matchLabels lab A sep f sub
  refine ⟨p,fun i Y dis => inheritTest (cap i) ?_ dis⟩
  have first (h : A (p i) ∈ D) : i = c (A (p i)) := by
    simpa [f,h] using hp i
  refine ⟨gain i _ first,fun z hz => ⟨_,ht (A (p i)),(best _ _ hz).trans (gain i _ ?_)⟩⟩
  intro hy
  by_cases h : A (p i) ∈ D
  · exact (first h).trans (lab.2.2.2 _ h _ hy (ht _))
  simpa [f,h,hy] using hp i
