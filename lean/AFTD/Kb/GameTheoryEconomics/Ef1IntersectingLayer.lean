import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1EnvelopeTransfer
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers

/-!
# ef1_intersecting_layer

Topic: fair_division   Node: dbf75d771c30

Provenance: helper lemma. For ef1_four_vacancy_second_round. OP-4560, Open Question 1 in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves EF1 for three arbitrary agents. For four agents see also https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4560-9/ for three agreeing rankings and a binary fourth.

Let there be n observers with n positive. Outside a pairwise intersecting family D they give every set exactly the same score. No member of D can be reduced to another member by erasing one item. There is a common upper bound w satisfying the matching hypotheses with d equal to one.
-/

open Finset EfVacant EfEnvelope in
/-- Agreement away from a pairwise intersecting family with no adjacent sets gives the matching bounds for any number of agents. -/
theorem ef1_intersecting_layer {n m : ℕ} [NeZero n] (v : Rows n m)
    (D : Set (Bag m))
    (shared : ∀ X, X ∉ D → ∀ i j, v i X = v j X)
    (overlap : ∀ X ∈ D, ∀ Y ∈ D, ¬ Disjoint X Y)
    (layer : ∀ X ∈ D, ∀ g ∈ X, X.erase g ∉ D) :
    ∃ w : Bag m → ℝ, (∀ i X, v i X ≤ w X) ∧ budget v w 1 ∧ support v w 1 := by
  classical
  have pick (X : Bag m) : ∃ i, ∀ j, v j X ≤ v i X := by
    obtain ⟨i,_,ok⟩ := exists_max_image univ (fun i => v i X) univ_nonempty
    exact ⟨i,fun j => ok j (mem_univ _)⟩
  choose f hf using pick
  let w := fun X => v (f X) X
  have agree (i X) (h : X ∉ D) : w X = v i X := shared X h _ _
  refine ⟨w,fun i X => hf X i,?_,?_⟩
  · intro i A S sep low
    apply card_le_one.mpr
    intro j hj k hk
    by_contra ne
    obtain ⟨X,s,e⟩ := low j hj
    obtain ⟨Y,t,a⟩ := low k hk
    exact overlap X (by by_contra h; exact e.ne (agree i X h).symm)
      Y (by by_contra h; exact a.ne (agree i Y h).symm)
      ((sep j hj k hk ne).mono (subshort s) (subshort t))
  intro X
  have offer : ∃ i, keeps (v i) w X := by
    by_cases xd : X ∈ D
    · refine ⟨f X,le_rfl,fun Z s => ⟨Z,s,?_⟩⟩
      rcases s with rfl|⟨g,hg,rfl⟩
      · exact le_rfl
      exact (agree _ _ (layer X xd g hg)).le
    let C := insert X (X.image fun g => X.erase g)
    have cm (Z) (s : Short Z X) : Z ∈ C := by
      rcases s with rfl|⟨g,hg,rfl⟩
      · exact mem_insert_self .. 
      exact mem_insert_of_mem (mem_image_of_mem _ hg)
    obtain ⟨T,t,le⟩ := exists_max_image C w (insert_nonempty ..)
    have ts : Short T X := by
      rcases mem_insert.mp t with h|h
      · exact .inl h
      obtain ⟨g,hg,e⟩ := mem_image.mp h
      exact .inr ⟨g,hg,e.symm⟩
    exact ⟨f T,(agree _ _ xd).le,fun Z s => ⟨T,ts,le Z (cm Z s)⟩⟩
  obtain ⟨i,hi⟩ := offer
  refine ⟨{i},by simp,fun j hj => ?_⟩
  rwa [mem_singleton.mp hj]
