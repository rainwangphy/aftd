import AFTD.Prelude
import AFTD.Kb.Tcs.KneserShiftPrefixLeft
import AFTD.Kb.Tcs.KneserShiftPrefixRight
import AFTD.Kb.Tcs.KneserShiftMinimize

/-!
# kneser_overlap_opposite_shifts

Topic: combinatorics   Node: a4f75fb0f607

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Opposite shifts in arXiv:2612.43430 §2, in particular Lemma 2.1, applied to the endpoint reduction for arXiv:2612.42004 Conjecture 4.

Two intersecting families of k-subsets of the first N natural numbers can be replaced, without decreasing their union, by two such families closed under all shifts toward smaller and larger positions respectively. The shift order at fixed size is expressed by all prefix counts.
-/

open Finset in
theorem kneser_overlap_opposite_shifts {N k : ℕ} (A B : Finset (Finset ℕ))
    (uniform : ∀ X ∈ A ∪ B, X ⊆ range N ∧ X.card = k)
    (ai : ∀ X ∈ A, ∀ Y ∈ A, ¬Disjoint X Y)
    (bi : ∀ X ∈ B, ∀ Y ∈ B, ¬Disjoint X Y) :
    ∃ R S : Finset (Finset ℕ), (A ∪ B).card ≤ (R ∪ S).card ∧
      (∀ X ∈ R ∪ S, X ⊆ range N ∧ X.card = k) ∧
      (∀ X ∈ R, ∀ Y ∈ R, ¬Disjoint X Y) ∧
      (∀ X ∈ S, ∀ Y ∈ S, ¬Disjoint X Y) ∧
      (∀ X ∈ R, ∀ T ⊆ range N, T.card = X.card →
        (∀ j ≤ N, (X ∩ range j).card ≤ (T ∩ range j).card) → T ∈ R) ∧
      (∀ X ∈ S, ∀ T ⊆ range N, T.card = X.card →
        (∀ j ≤ N, (T ∩ range j).card ≤ (X ∩ range j).card) → T ∈ S) := by
  obtain ⟨R, S, hc, _, hu, ir, is', stab⟩ := kneser_shift_minimize A B uniform ai bi
  refine ⟨R, S, hc.le, hu, ir, is', ?_, ?_⟩
  · apply kneser_shift_prefix_left R (fun X hx => (hu X (mem_union_left _ hx)).1)
    intro i j hij hj X hx
    rw [← (stab i j hij hj).1]
    exact UV.compress_mem_compression hx
  · apply kneser_shift_prefix_right S (fun X hx => (hu X (mem_union_right _ hx)).1)
    intro i j hij hj X hx
    rw [← (stab i j hij hj).2]
    exact UV.compress_mem_compression hx
