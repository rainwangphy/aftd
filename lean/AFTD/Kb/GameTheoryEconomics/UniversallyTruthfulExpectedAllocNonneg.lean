import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UniversallyTruthfulExpectedAlloc
import AFTD.Kb.GameTheoryEconomics.UniversallyTruthfulMechanism

/-!
# universally_truthful_expected_alloc_nonneg

Topic: mechanism_design   Node: f017bd7faa35

Provenance: helper lemma. arXiv:2612.01633 Section 2.1

For any universally truthful mechanism M, bidder i, and signal profile s, the expected allocation of bidder i at profile s is nonnegative.
-/

/-- The expected allocation probability of any bidder at any profile is nonnegative. -/
theorem universally_truthful_expected_alloc_nonneg
    {ι : Type*} [DecidableEq ι] {S : ι → Type*} [∀ i, Preorder (S i)]
    (M : UniversallyTruthfulMechanism ι S) (i : ι) (s : (k : ι) → S k) :
    0 ≤ universally_truthful_expected_alloc M i s := by
  dsimp [universally_truthful_expected_alloc]
  apply Finset.sum_nonneg
  intro m _
  apply mul_nonneg (M.prob_nonneg m)
  split_ifs <;> linarith
