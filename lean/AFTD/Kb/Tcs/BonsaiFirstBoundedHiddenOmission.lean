import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.BonsaiHookMoment

/-!
# bonsai_first_bounded_hidden_omission

Topic: combinatorics   Node: 9c097f1e527a

Provenance: formalization of a published result. Source: knowledgebase OP-4048

The first bounded hidden omission of order n with bound B_sz is the infimum in WithTop ℕ of the set of natural numbers k with 1 ≤ k < n for which there exist two rooted ancestor orders A, B on Fin n such that every vertex with strictly fewer than n descendants has strictly fewer than n - k and at most B_sz descendants in both A and B, bonsai_hook_row A (n - i) = bonsai_hook_row B (n - i) for all natural i < k, bonsai_hook_row A (n - k) ≠ bonsai_hook_row B (n - k), and bonsai_hook_moment A (n - k) = bonsai_hook_moment B (n - k), evaluating to ⊤ if no such k exists.
-/

/-- The minimum deficit k in {1, ..., n-1} where two n-vertex rooted trees with nonroot subtrees < n-k and ≤ B_sz have agreeing upper hook rows but disagree at k while matching hook moments; +∞ if none. -/
noncomputable def bonsai_first_bounded_hidden_omission (n : ℕ) (B_sz : ℕ) : WithTop ℕ :=
  sInf ((fun k : ℕ => (k : WithTop ℕ)) '' { k : ℕ | 1 ≤ k ∧ k < n ∧
    ∃ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A ∧ is_bonsai_ancestor_order B ∧
      (∀ x : Fin n, (bonsai_descendants A x).card < n → (bonsai_descendants A x).card < n - k ∧ (bonsai_descendants A x).card ≤ B_sz) ∧
      (∀ x : Fin n, (bonsai_descendants B x).card < n → (bonsai_descendants B x).card < n - k ∧ (bonsai_descendants B x).card ≤ B_sz) ∧
      (∀ i : ℕ, i < k → bonsai_hook_row A (n - i) = bonsai_hook_row B (n - i)) ∧
      bonsai_hook_row A (n - k) ≠ bonsai_hook_row B (n - k) ∧
      bonsai_hook_moment A (n - k) = bonsai_hook_moment B (n - k) })
