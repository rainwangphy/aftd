import AFTD.Prelude
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiFirstHiddenOmission
import AFTD.Kb.Tcs.BonsaiFirstBoundedHiddenOmission

/-!
# bonsai_first_hidden_omission_le_bounded

Topic: combinatorics   Node: dfab9c5fa2be

Provenance: helper lemma. arXiv:2612.18870 Record partitions determine rooted forests: a Hopf-algebraic approach, OP-4048

For every natural number n and branch size bound B_sz, the first hidden omission of order n is less than or equal to the first bounded hidden omission of order n with bound B_sz.
-/

/-- The first hidden omission is at most the first bounded hidden omission for any subtree bound. -/
theorem bonsai_first_hidden_omission_le_bounded (n B_sz : ℕ) :
    bonsai_first_hidden_omission n ≤ bonsai_first_bounded_hidden_omission n B_sz := by
  unfold bonsai_first_hidden_omission bonsai_first_bounded_hidden_omission
  apply sInf_le_sInf
  rintro _ ⟨k, hk, rfl⟩
  refine ⟨k, ?_, rfl⟩
  rcases hk with ⟨h1, h2, A, B, hA, hB, hrecA, hrecB, hrows, hrowk, hmomk⟩
  refine ⟨h1, h2, A, B, hA, hB, ?_, ?_, hrows, hrowk, hmomk⟩
  · intro x hx
    exact (hrecA x hx).1
  · intro x hx
    exact (hrecB x hx).1
