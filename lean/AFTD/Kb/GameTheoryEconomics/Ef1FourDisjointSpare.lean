import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLargerAssignedBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_four_disjoint_spare

Topic: fair_division   Node: cf0ad8eb3ce2

Provenance: original. Related work: Open Question 1, Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Related minimal envied subset argument in https://livrepository.liverpool.ac.uk/3122364/1/sicomp21EFX.pdf#page=11 for monotone goods. Here three arbitrary observers and four slots.

Fix a natural number m of items and three arbitrary real-valued set functions v on bundles of these items. A partition has four labeled slots, possibly empty. Available v X R means there is such a partition in which the three observers occupy distinct slots with respective bundles R i, the remaining slot holds X, and each observer passes EF1 against every slot. This means the rival has value at most the observer's own, either directly or after deleting one item from their union on both sides. A shortening is the bundle itself or that bundle with one item removed. Let S and R satisfy Available v S R. Suppose there is no T with Available v univ T for the entire item set univ. Then there exist X and T with Available v X T, with S and X disjoint and with S contained in T i for some i (equality allowed).
-/

namespace EfAnchor
open Finset EfVacant
variable {m : ℕ} {v : TripleProfile m} {S : Bag m} {R : Row m}

lemma apart2 (h : Available v S R) (i j) (ij : i ≠ j) : Disjoint (R i) (R j) := by
  obtain ⟨⟨A,part,f,inj,t,ne,_,eq⟩,_⟩ := h
  rw [eq,eq]
  exact disjoint_left.mpr fun g hg hg' => ij (inj ((part g).unique hg hg'))

lemma swap (h : Available v S R) (i) (ok : ∀ j, Test (v i) S (R j)) :
    ∃ T, Available v (R i) T ∧ T i = S := by
  obtain ⟨⟨A,part,f,inj,t,ne,st,eq⟩,pass,pair⟩ := h
  let T : Row m := fun j => if j = i then S else R j
  let g (j) := if j = i then t else f j
  refine ⟨T,⟨⟨A,part,g,?_,f i,?_,eq i,?_⟩,?_,?_⟩,by simp [T]⟩
  · intro j k jk
    by_cases hj : j = i
    · subst j
      by_contra nk
      exact ne k (by simpa [g,Ne.symm nk] using jk.symm)
    by_cases hk : k = i
    · subst k
      exact False.elim (ne j (by simpa [g,hj] using jk))
    exact inj (by simpa [g,hj,hk] using jk)
  · intro j
    by_cases hj : j = i
    · simpa [g,hj] using (ne i).symm
    simpa [g,hj] using mt (@inj j i) hj
  · intro j
    by_cases hj : j = i <;> simp [g,T,hj,st,eq]
  · intro j
    by_cases hj : j = i
    · subst j
      simpa [T] using ok i
    simpa [T,hj] using pair j i
  · intro j k
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · subst k
        exact .inl le_rfl
      simpa [T,hk] using ok k
    by_cases hk : k = i
    · simpa [T,hj,hk] using pass j
    simpa [T,hj,hk] using pair j k

lemma bidding (h : Available v S R) (no : ¬ ∃ i, ∀ j, Test (v i) S (R j)) :
    Offers v S := by
  have bid (i) : ∃ B, B ⊆ R i ∧ v i S < v i B := by
    obtain ⟨j,bad⟩ := not_forall.mp (fun e => no ⟨i,e⟩)
    have lo (Y) (y : Short Y (R j)) : v i S < v i Y :=
      lt_of_not_ge (fun l => bad ((test_iff (apart h j)).mpr (.inl ⟨Y,y,l⟩)))
    by_cases ij : i = j
    · subst j
      exact ⟨R i,Subset.rfl,lo _ (.inl rfl)⟩
    rcases (test_iff (apart2 h i j ij)).mp (h.2.2 i j) with ⟨Y,y,u⟩|⟨Y,y,u⟩
    · exact ⟨R i,Subset.rfl,(lo Y y).trans_le u⟩
    refine ⟨Y,?_,(lo _ (.inl rfl)).trans_le u⟩
    rcases y with rfl|⟨g,_,rfl⟩
    · exact Subset.rfl
    exact erase_subset _ _
  choose B sub hi using bid
  exact ⟨B,fun i => disjoint_of_subset_right (sub i) (apart h i),
    fun i j ne => disjoint_of_subset_left (sub i) (disjoint_of_subset_right (sub j) (apart2 h i j ne)),hi⟩
end EfAnchor

open Finset EfVacant in
theorem ef1_four_disjoint_spare {m : ℕ} (v : TripleProfile m) (S : Bag m)
    (R : Fin 3 → Bag m) (h : Available v S R) (no : ¬ ∃ T, Available v univ T) :
    ∃ X T, Available v X T ∧ Disjoint S X ∧ ∃ i, S ⊆ T i := by
  by_cases yes : ∃ i, ∀ j, Test (v i) S (R j)
  · obtain ⟨i,ok⟩ := yes
    obtain ⟨T,ht,e⟩ := EfAnchor.swap h i ok
    exact ⟨R i,T,ht,apart h i,i,e.symm.subset⟩
  obtain ⟨B,d,a,p⟩ := EfAnchor.bidding h yes
  obtain ⟨X,T,ht,⟨i,s⟩,_⟩ := ef1_four_larger_assigned_bundle v S B d a p no
  exact ⟨X,T,ht,disjoint_of_subset_left s.1 (apart ht i).symm,i,s.1⟩
