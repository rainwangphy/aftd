import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed

/-!
# matching_retention_label_count

Topic: combinatorics   Node: 626ffd56b3e6

Provenance: helper lemma. IN-3269. OP-4566, arXiv:1801.05471 Conjecture 3. A form of the lower shattering inequality for the cut approach, adapting the coordinate proof of Lemma 6.

For any family S of vertex subsets of W, give each X in S finitely many labels. For each label i at X assume the cuts of W with one prescribed intersection with X all belong to K and bear label i. Different labels cannot be borne by the same cut in K. The sum of the numbers of labels over all X in S is at most the size of K.
-/

namespace Retain.Cuts
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V]

private lemma splitCount {a : V} {W : Finset V} (ha : a ∉ W)
    (P : Finset V → Prop) [DecidablePred P] :
    ((insert a W).powerset.filter P).card =
      (W.powerset.filter P).card +
      (W.powerset.filter fun X => P (insert a X)).card := by
  rw [Finset.card_filter, Finset.sum_powerset_insert ha, Finset.card_filter,
    Finset.card_filter]


theorem expand (W : Finset V) (R : Finset V → Finset V → Prop)
    (h : ∀ ⦃A B C D⦄, A ⊆ C → B ⊆ D → R A B → R C D) :
    (W.powerset.filter fun X => ∃ U ∈ X.powerset, R U (X \ U)).card ≤
    (W.powerset.filter fun X => R X (W \ X)).card := by
  induction W using Finset.induction_on generalizing R with
  | empty =>
    apply Finset.card_le_card
    intro X hx
    obtain ⟨hX, U, hu, e⟩ := Finset.mem_filter.mp hx
    have a : X = ∅ := by simpa using hX
    subst X
    have b : U = ∅ := by simpa using hu
    subst U
    exact Finset.mem_filter.mpr ⟨hX, e⟩
  | @insert a W ha ih =>
    let L := W.powerset.filter fun X => ∃ U ∈ X.powerset, R U (insert a (X \ U))
    let Q := W.powerset.filter fun X => ∃ U ∈ X.powerset, R (insert a U) (X \ U)
    have left := ih (fun X Y => R X (insert a Y)) (by
      intro A B C D ac bd r
      exact h ac (Finset.insert_subset_insert a bd) r)
    have right := ih (fun X Y => R (insert a X) Y) (by
      intro A B C D ac bd r
      exact h (Finset.insert_subset_insert a ac) bd r)
    have lo : (W.powerset.filter fun X => ∃ U ∈ X.powerset, R U (X \ U)) ⊆ L ∩ Q := by
      intro X hX
      obtain ⟨x,U,u,r⟩ := Finset.mem_filter.mp hX
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨x,U,u,h (Finset.Subset.refl _) (Finset.subset_insert a _) r⟩,
         Finset.mem_filter.mpr ⟨x,U,u,h (Finset.subset_insert a _) (Finset.Subset.refl _) r⟩⟩
    have hi : (W.powerset.filter fun X =>
        ∃ U ∈ (insert a X).powerset, R U (insert a X \ U)) ⊆ L ∪ Q := by
      intro X hX
      obtain ⟨x,U,u,r⟩ := Finset.mem_filter.mp hX
      have ax := Finset.notMem_of_mem_powerset_of_notMem x ha
      rw [Finset.powerset_insert] at u
      rcases Finset.mem_union.mp u with hU | hU
      · rw [Finset.insert_sdiff_of_notMem X
          (Finset.notMem_of_mem_powerset_of_notMem hU ax)] at r
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨x,U,hU,r⟩))
      · obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hU
        rw [Finset.insert_sdiff_insert,Finset.sdiff_insert_of_notMem ax] at r
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨x,T,ht,r⟩))
    have r0 : (W.powerset.filter fun X => R X (insert a W \ X)) =
        (W.powerset.filter fun X => R X (insert a (W \ X))) := by
      apply Finset.filter_congr
      intro X hX
      rw [Finset.insert_sdiff_of_notMem W (Finset.notMem_of_mem_powerset_of_notMem hX ha)]
    have r1 : (W.powerset.filter fun X => R (insert a X) (insert a W \ insert a X)) =
        (W.powerset.filter fun X => R (insert a X) (W \ X)) := by
      apply Finset.filter_congr
      intro X _
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem ha]
    rw [splitCount ha, splitCount ha, r0, r1]
    refine (Nat.add_le_add (Finset.card_le_card lo) (Finset.card_le_card hi)).trans ?_
    rw [Nat.add_comm, Finset.card_union_add_card_inter]
    exact Nat.add_le_add left right


def forced (W : Finset V) (K : Finset (Finset V)) (P : Finset V → Prop)
    (B C : Finset V) : Prop :=
  ∀ Y ⊆ W, B ⊆ Y → Disjoint Y C → Y ∈ K ∧ P Y
end Retain.Cuts

open Finset Retain.Cuts

theorem matching_retention_label_count {V ι : Type} [DecidableEq V] [DecidableEq ι]
    (W : Finset V) (S K : Finset (Finset V)) (L : Finset V → Finset ι)
    (mark : ι → Finset V → Prop)
    (inside : S ⊆ W.powerset)
    (unique : ∀ Y ∈ K, ∀ i j, mark i Y → mark j Y → i = j)
    (faces : ∀ X ∈ S, ∀ i ∈ L X, ∃ U ⊆ X,
      ∀ Y ⊆ W, Y ∩ X = U → Y ∈ K ∧ mark i Y) :
    (∑ X ∈ S, (L X).card) ≤ K.card := by
  classical
  let D := S.biUnion L
  let A (i : ι) := S.filter fun X => i ∈ L X
  let T (i : ι) := K.filter (mark i)
  have one (i : ι) : (A i).card ≤ (T i).card := by
    let R := Retain.Cuts.forced W K (mark i)
    have mono : ∀ ⦃a b c d⦄, a ⊆ c → b ⊆ d → R a b → R c d := by
      intro a b c d ac bd h Y y s t
      exact h Y y (ac.trans s) (Disjoint.mono_right bd t)
    refine (card_le_card ?_).trans ((Retain.Cuts.expand W R mono).trans (card_le_card ?_))
    · intro X hx
      obtain ⟨s,v⟩ := mem_filter.mp hx
      obtain ⟨U,u,p⟩ := faces X s i v
      refine mem_filter.mpr ⟨inside s,U,mem_powerset.mpr u,?_⟩
      intro Y y e d
      apply p Y y
      apply Subset.antisymm _ (subset_inter e u)
      intro x h
      by_contra a
      exact disjoint_left.mp d (mem_inter.mp h).1 (mem_sdiff.mpr ⟨(mem_inter.mp h).2,a⟩)
    · intro Y hy
      obtain ⟨s,r⟩ := mem_filter.mp hy
      exact mem_filter.mpr (r Y (mem_powerset.mp s) (Subset.refl _) disjoint_sdiff_self_right)
  have sep : Set.PairwiseDisjoint (↑D : Set ι) T := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro Y a b
    exact ne (unique Y (mem_filter.mp a).1 i j (mem_filter.mp a).2 (mem_filter.mp b).2)
  have eq : (∑ X ∈ S, (L X).card) = ∑ i ∈ D, (A i).card := by
    calc
      _ = ∑ X ∈ S, (D.filter fun i => i ∈ L X).card := by
        refine sum_congr rfl fun X hx => ?_
        have e : (D.filter fun i => i ∈ L X) = L X := by
          ext i
          simp only [mem_filter, and_iff_right_iff_imp]
          exact fun h => mem_biUnion.mpr ⟨X,hx,h⟩
        rw [e]
      _ = _ := by
        simp only [A,card_filter]
        rw [sum_comm]
  rw [eq]
  refine (sum_le_sum fun i _ => one i).trans ?_
  rw [← card_biUnion sep]
  exact card_le_card (biUnion_subset.mpr fun i _ => filter_subset _ _)
