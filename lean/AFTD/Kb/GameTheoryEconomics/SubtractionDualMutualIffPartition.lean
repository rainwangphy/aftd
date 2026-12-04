import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionDualCriterion
import AFTD.Kb.GameTheoryEconomics.SubtractionDual

/-!
# subtraction_dual_mutual_iff_partition

Topic: combinatorial_games   Node: 29349b631069

Provenance: formalization of a published result. Source: arXiv:2612.03458 Section 3, proof of Theorem 3.2 (Reflexivity Criteria and Minimality in Subtraction Games)

For any natural number n and any subsets S, T ⊆ (Fin n → ℕ) not containing 0, T = subtraction_dual S and S = subtraction_dual T if and only if {0} ∪ T ∪ S ∪ (T + S) = Set.univ and the list of sets [{0}, T, S, T + S] is pairwise disjoint.
-/

open Pointwise in
private lemma subtraction_dual_mutual_iff_partition_pairwise {n : ℕ} (A T S U : Set (Fin n → ℕ)) :
    ([A, T, S, U].Pairwise Disjoint) ↔
      (Disjoint (A ∪ T) (S ∪ U) ∧ Disjoint (A ∪ S) (T ∪ U)) := by
  simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
    forall_eq_or_imp, IsEmpty.forall_iff, and_true, Set.disjoint_union_left,
    Set.disjoint_union_right]
  tauto

open Pointwise in
/-- Two subtraction sets S and T are mutual duals if and only if {0}, T, S, and T + S partition the position space. -/
lemma subtraction_dual_mutual_iff_partition {n : ℕ} {S T : Set (Fin n → ℕ)}
    (hS : 0 ∉ S) (hT : 0 ∉ T) :
    (T = subtraction_dual S ∧ S = subtraction_dual T) ↔
      ({0} ∪ T ∪ S ∪ (T + S) = (Set.univ : Set (Fin n → ℕ)) ∧
        [({0} : Set (Fin n → ℕ)), T, S, T + S].Pairwise Disjoint) := by
  rw [subtraction_dual_criterion hS hT,
    subtraction_dual_criterion (S := T) (T := S) hT hS]
  rw [add_comm T S]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨?_, ?_⟩
    · rw [← h1]; ext x; simp only [Set.mem_union, Set.mem_singleton_iff]; tauto
    · exact (subtraction_dual_mutual_iff_partition_pairwise _ T S (S + T)).mpr ⟨h2, h4⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨hd1, hd2⟩ :=
      (subtraction_dual_mutual_iff_partition_pairwise _ T S (S + T)).mp h2
    refine ⟨⟨?_, hd1⟩, ⟨?_, hd2⟩⟩
    · rw [← h1]; ext x; simp only [Set.mem_union, Set.mem_singleton_iff]; tauto
    · rw [← h1]; ext x; simp only [Set.mem_union, Set.mem_singleton_iff]; tauto
