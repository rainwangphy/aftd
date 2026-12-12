import AFTD.Prelude
import AFTD.Kb.Tcs.IsLeftShifted
import AFTD.Kb.Tcs.LinkRecursionCardPartition
import AFTD.Kb.Tcs.ThreeMatchingFreeOfSubset
import AFTD.Kb.Tcs.LinkRecursionFiberOneThreeMatchingFree

/-!
# link_recursion_three_matching_free

Topic: combinatorics   Node: 36dd78ebcef0

Provenance: formalization of a published result. Source: arXiv:2612.17085, The Erdős Matching Conjecture for families with no three pairwise disjoint edges: the cases r = 4, 5 and 6, Lemma 3.1

Let n and r be natural numbers with 3 * r ≤ n and 1 ≤ r. Let F be an r-uniform left-shifted family of subsets of Fin n containing no three pairwise disjoint members. Let v : Fin n := ⟨n - 1, by omega⟩, let F0 = F.filter (fun e => v ∉ e), and let F1 = (F.filter (fun e => v ∈ e)).image (fun e => e.erase v). Then F.card = F0.card + F1.card, every member of F0 has cardinality r and does not contain v, every member of F1 has cardinality r - 1 and does not contain v, F0 contains no three pairwise disjoint members, and F1 contains no three pairwise disjoint members.
-/

/-- Link recursion decomposition of an r-uniform left-shifted family with no 3-matching on Fin n into subfamilies F0 and F1. -/
theorem link_recursion_three_matching_free
    (n r : ℕ) (hn : 3 * r ≤ n) (hr : 1 ≤ r)
    (F : Finset (Finset (Fin n)))
    (hF_unif : ∀ e ∈ F, e.card = r)
    (hF_shift : is_left_shifted F)
    (hF_match : ¬ ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, Disjoint a b ∧ Disjoint a c ∧ Disjoint b c) :
    let v : Fin n := ⟨n - 1, by omega⟩
    let F0 := F.filter (fun e => v ∉ e)
    let F1 := (F.filter (fun e => v ∈ e)).image (fun e => e.erase v)
    F.card = F0.card + F1.card ∧
    (∀ e ∈ F0, e.card = r ∧ v ∉ e) ∧
    (∀ e ∈ F1, e.card = r - 1 ∧ v ∉ e) ∧
    (¬ ∃ a ∈ F0, ∃ b ∈ F0, ∃ c ∈ F0, Disjoint a b ∧ Disjoint a c ∧ Disjoint b c) ∧
    (¬ ∃ a ∈ F1, ∃ b ∈ F1, ∃ c ∈ F1, Disjoint a b ∧ Disjoint a c ∧ Disjoint b c) := by
  intro v F0 F1
  refine ⟨link_recursion_card_partition F v, ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [Finset.mem_filter] at he
    exact ⟨hF_unif e he.1, he.2⟩
  · intro e he
    rw [Finset.mem_image] at he
    obtain ⟨a, ha, rfl⟩ := he
    rw [Finset.mem_filter] at ha
    exact ⟨by rw [Finset.card_erase_of_mem ha.2, hF_unif a ha.1], Finset.notMem_erase v a⟩
  · exact three_matching_free_of_subset (Finset.filter_subset _ _) hF_match
  · exact link_recursion_fiber_one_three_matching_free n r hn hr F hF_unif hF_shift hF_match
