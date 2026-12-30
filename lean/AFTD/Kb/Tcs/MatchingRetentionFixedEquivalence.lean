import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionFixedProjection
import AFTD.Kb.Tcs.MatchingRetentionOfPivotBudget
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.HypergraphMatchingNumber

/-!
# matching_retention_fixed_equivalence

Topic: combinatorics   Node: e07e63ce09f6

Provenance: helper lemma. IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. Reformulation through the one-site projection.

On a ground U enlarged by one fresh site, the rank-at-most-(k+1) retention bound for all nonempty-edge games is equivalent to the following bound on U. If every loser can join a disjoint k-packing without the union already having rank k+1, and the rank is at most k+1, then 2^k times the sum of the numbers of (k+1)-tops and losers is at most the cube size.
-/

open Finset Retain Retain.Lock in
/-- On a ground U enlarged by one fresh site, the rank-at-most-(k+1) retention bound for all nonempty-edge games is equivalent to the following bound on U. If every loser can join a disjoint k-packing without the union already having rank k+1, and the rank is at most k+1, then 2^k times the sum of the numbers of (k+1)-tops and losers is at most the cube size. -/
theorem matching_retention_fixed_equivalence {V : Type} [DecidableEq V]
    (U : Finset V) (v : V) (k : ℕ) (hv : v ∉ U) :
    (∀ H : Finset (Finset V), (∀ a ∈ H, a.Nonempty) →
      ¬ Pack H (insert v U) (k+2) →
      2^(k+1) * total H (insert v U) (k+1) ≤ 2^(insert v U).card) ↔
    (∀ H : Finset (Finset V), (∀ a ∈ H, a.Nonempty) →
      ¬ Pack H U (k+2) → Fixed H U k →
      2^k * (total H U (k+1) + loss H U) ≤ 2^U.card) := by
  have halve_count (x : ℕ) : 2^(k+1) * x ≤ 2^(insert v U).card ↔
      2^k * x ≤ 2^U.card := by
    rw [card_insert_of_notMem hv, pow_succ, pow_succ, mul_right_comm (2^k)]
    omega
  constructor
  · intro h H hn hp hf
    obtain ⟨G,s,_,e⟩ := (matching_retention_fixed_projection H U v k hv hn hp).mp hf
    rw [← e]
    exact (halve_count _).mp (h G s.1 s.2.1)
  · intro h H hn hp
    by_cases r : Pack H (insert v U) (k+1)
    · obtain ⟨G,hg,gn,gp,gs⟩ := Budget.close hn hp r
      have s : Sat G (insert v U) k := ⟨gn,gp,gs⟩
      have m : total H (insert v U) (k+1) ≤ total G (insert v U) (k+1) :=
        cnt_le fun _ _ t => change_edges t (fun _ a _ => hg a)
      apply (Nat.mul_le_mul_left _ m).trans
      rw [halve_count,counted hv s]
      exact h G gn (fun t => gp (grow t (subset_insert _ _))) (upper hv s)
    · rw [cnt_no r,mul_zero]
      exact Nat.zero_le _
