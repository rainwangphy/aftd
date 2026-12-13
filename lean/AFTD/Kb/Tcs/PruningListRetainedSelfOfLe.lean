import AFTD.Prelude
import AFTD.Kb.Tcs.PruningListRetained
import AFTD.Kb.Tcs.PruningListSize
import AFTD.Kb.Tcs.GreedyPrunedRoots
import AFTD.Kb.Tcs.PruningListSite

/-!
# pruning_list_retained_self_of_le

Topic: graphs   Node: c3bb2c1c69f8

Provenance: helper lemma. Partial result for OP-3543 (the claim that the list is nonempty), in the range K ≤ (D - 1)(Δ - 2) where the caterpillar fits.

For natural numbers D, Δ, K with Δ - 2 ≤ K and K ≤ (D - 1) * (Δ - 2), pruning_list_retained D Δ K K holds: with s = K attached roots the greedy pass prunes every root, the result is the caterpillar of order D + 1 + K, and it is in the list. In particular the list of OP-3543 is nonempty whenever K ≤ (D - 1)(Δ - 2).
-/

theorem in1936_greedy_all (n : ℕ) (desc : ℕ → ℕ) : ∀ (L : List ℕ) (N : ℕ), n + (L.map desc).sum ≤ N → greedy_pruned_roots n desc L N = L := by
  intro L
  induction L with
  | nil => intro N _; simp [greedy_pruned_roots]
  | cons i rest ih =>
    intro N h
    simp only [List.map_cons, List.sum_cons] at h
    have h1 : n + desc i ≤ N := by omega
    simp only [greedy_pruned_roots, h1, if_true]
    rw [ih (N - desc i) (by omega)]

theorem in1936_range_sum (f : ℕ → ℕ) (K : ℕ) : ((List.range K).map f).sum = ∑ r ∈ Finset.range K, f r := by
  induction K with
  | zero => simp
  | succ K ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem in1936_size_abs (n0 K : ℕ) (full : ℕ → ℕ) (hfull : ∀ r, 1 ≤ full r) (rel : ℕ → ℕ → Prop) [DecidableRel rel] (i : ℕ) (hi : i < K) :
    (if i ∈ greedy_pruned_roots (n0 + K) (fun r => full r - 1) ((List.range K).insertionSort rel) (n0 + ∑ r ∈ Finset.range K, full r) then 1 else full i) = 1 := by
  have hperm := List.perm_insertionSort rel (List.range K)
  have hs : (((List.range K).insertionSort rel).map fun r => full r - 1).sum = ∑ r ∈ Finset.range K, (full r - 1) := by
    rw [(hperm.map _).sum_eq, in1936_range_sum]
  have hsum : ∑ r ∈ Finset.range K, full r = ∑ r ∈ Finset.range K, (full r - 1) + K := by
    have : ∀ r ∈ Finset.range K, full r = (full r - 1) + 1 := fun r _ => by have := hfull r; omega
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]; simp
  rw [in1936_greedy_all _ _ _ _ (by rw [hs, hsum]; omega)]
  rw [if_pos (hperm.mem_iff.mpr (List.mem_range.mpr hi))]

/-- With s = K roots everything is pruned and the caterpillar is retained, so the list is nonempty for K ≤ (D-1)(Δ-2). -/
theorem pruning_list_retained_self_of_le (D Δ K : ℕ) (h1 : Δ - 2 ≤ K) (h2 : K ≤ (D - 1) * (Δ - 2)) : pruning_list_retained D Δ K K := by
  refine ⟨h1, le_rfl, h2, ?_⟩
  have key : ∀ i ∈ Finset.range K, pruning_list_size D Δ K K i = 1 := by
    intro i hi
    simp only [pruning_list_size]
    exact in1936_size_abs (D + 1) K _ (fun r => by
      rw [Finset.sum_range_succ']; simp) _ i (Finset.mem_range.mp hi)
  rw [Finset.sum_congr rfl key]; simp
