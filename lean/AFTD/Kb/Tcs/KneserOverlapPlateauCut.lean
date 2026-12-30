import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapShortTransport

/-!
# kneser_overlap_plateau_cut

Topic: combinatorics   Node: 41c0d2b674c3

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two opposite changes on a constant threshold component. The rank restriction was tested in experiment 94471.

Take tagged finite subsets S,T whose source traces belong to C. Suppose source mass in every upward closed part of C is at most the corresponding target mass. Assume the insertion, deletion and scaling hypotheses of the short transport inequality. Then any source and target subcollections with no horizontally comparable pair at rank increase at most s have combined mass at most the total target mass.
-/

open Finset in
theorem kneser_overlap_plateau_cut {h s : ℕ} (hs : 1 ≤ s)
    (C : Finset (Finset (Fin h)))
    (S T : Finset (Finset (Fin h) × Fin 2))
    (a b : Finset (Fin h) × Fin 2 → ℕ)
    (pa : ∀ x ∈ S, 0 < a x) (sc : ∀ x ∈ S, x.1 ∈ C)
    (hall : ∀ U ⊆ C, (∀ A ∈ U, ∀ B ∈ C, A ⊆ B → B ∈ U) →
      (∑ x ∈ S, if x.1 ∈ U then a x else 0) ≤ ∑ y ∈ T, if y.1 ∈ U then b y else 0) :
    let r (x : Finset (Fin h) × Fin 2) := x.1.card + x.2.val
    let up (i : Fin h) (x : Finset (Fin h) × Fin 2) := (insert i x.1,x.2)
    let dn (i : Fin h) (y : Finset (Fin h) × Fin 2) := (y.1.erase i,y.2)
    (∀ x ∈ S, ∀ y ∈ T, x.1 ⊆ y.1 → r x+s < r y →
      ∀ i ∈ y.1, i ∉ x.1 → up i x ∈ S ∧ dn i y ∈ T) →
    (∀ i, ∀ x ∈ S, i ∉ x.1 → up i x ∈ S →
      ∀ y ∈ T, i ∈ y.1 → dn i y ∈ T → r y = r x+s+1 →
        a x * b y ≤ a (up i x) * b (dn i y)) →
    ∀ X ⊆ S, ∀ Y ⊆ T, (∀ x ∈ X, ∀ y ∈ Y, x.1 ⊆ y.1 → r x+s < r y) →
      (∑ x ∈ X, a x) + (∑ y ∈ Y, b y) ≤ ∑ y ∈ T, b y := by
  classical
  intro r up dn closed swap X xs Y yt sep
  obtain ⟨U,us,V,vt,avoid,m⟩ :=
    kneser_overlap_short_transport hs S T a b pa closed swap X xs Y yt sep
  let Z := C.filter fun A => ∃ x ∈ U, x.1 ⊆ A
  have upZ : ∀ A ∈ Z, ∀ B ∈ C, A ⊆ B → B ∈ Z := by
    intro A ha B hb ab
    obtain ⟨_,x,hx,xa⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hb,x,hx,Subset.trans xa ab⟩
  have le := hall Z (filter_subset _ _) upZ
  rw [← sum_filter,← sum_filter] at le
  have inU : U ⊆ S.filter fun x => x.1 ∈ Z := by
    intro x hx
    exact mem_filter.mpr ⟨us hx,mem_filter.mpr ⟨sc _ (us hx),x,hx,Subset.rfl⟩⟩
  have inV : V ⊆ T.filter fun y => y.1 ∉ Z := by
    intro y hy
    refine mem_filter.mpr ⟨vt hy,?_⟩
    intro he
    obtain ⟨_,x,hx,sub⟩ := mem_filter.mp he
    exact avoid x hx y hy sub
  apply m.trans
  apply (Nat.add_le_add ((sum_le_sum_of_subset inU).trans le)
    (sum_le_sum_of_subset (f := b) inV)).trans
  exact (sum_filter_add_sum_filter_not T (fun y => y.1 ∈ Z) b).le
