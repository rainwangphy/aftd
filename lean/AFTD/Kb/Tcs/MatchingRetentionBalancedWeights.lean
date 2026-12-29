import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionLabelCount
import AFTD.Kb.Tcs.MatchingRetentionSignatureSum
import AFTD.Kb.Tcs.MatchingRetentionDistinctSignatures

/-!
# matching_retention_balanced_weights

Topic: combinatorics   Node: fd681605362c

Provenance: original. Related work: IN-3269. OP-4566, arXiv:1801.05471 Conjecture 3. Weighted sufficient condition for the matching conjecture. The proof uses the count of marked splits from OP-87 and the disjoint occurrence inequality.

Let H be a finite hypergraph of nonempty finite sets in any vertex type, W a finite subset of vertices, and p a natural number such that no p+1 pairwise disjoint members of H lie inside W. Give every finite vertex set an integer weight. Assume every family of p pairwise disjoint members of H contained in W has the same total weight. Assume also that for every subset X of W containing p pairwise disjoint members of H, one can choose such a family M of size p inside X so that any two subfamilies of M with the same cardinality and the same weight sum are equal. Then 2^p times the number of subsets of W containing p pairwise disjoint members of H is at most 2^|W|.
-/

open Finset Retain Retain.Cuts

theorem matching_retention_balanced_weights {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (W : Finset V) (p : ℕ)
    (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (w : Finset V → ℤ) (totalWeight : ℤ)
    (fixed : ∀ M : Finset (Finset V), M.card = p → fits H W M →
      ∑ e ∈ M, w e = totalWeight)
    (rich : ∀ X ⊆ W, Pack H X p →
      ∃ M : Finset (Finset V), M.card = p ∧ fits H X M ∧
        ∀ A ⊆ M, ∀ B ⊆ M, A.card = B.card → ∑ e ∈ A, w e = ∑ e ∈ B, w e → A = B) :
    2 ^ p * total H W p ≤ 2 ^ W.card := by
  let key := fun M : Finset (Finset V) => (M.card, ∑ e ∈ M, w e)
  have check : stable H W p key := by
    intro A B T d e f g a b
    have s := fixed _ ((card_union_of_disjoint d).trans a) f
    have t := fixed _ ((card_union_of_disjoint e).trans b) g
    rw [sum_union d] at s
    rw [sum_union e] at t
    exact Prod.ext (Nat.add_right_cancel (a.trans b.symm)) (add_right_cancel (s.trans t.symm))
  apply matching_retention_distinct_signatures H W p hne hp key check
  intro X hx h
  obtain ⟨M,c,f,q⟩ := rich X hx h
  refine ⟨M,c,f,?_⟩
  intro A a B b e
  exact q A (mem_powerset.mp a) B (mem_powerset.mp b) (congrArg Prod.fst e) (congrArg Prod.snd e)
