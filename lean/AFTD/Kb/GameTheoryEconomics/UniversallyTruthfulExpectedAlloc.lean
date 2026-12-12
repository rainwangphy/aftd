import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UniversallyTruthfulMechanism

/-!
# universally_truthful_expected_alloc

Topic: mechanism_design   Node: e679ed789d1f

Provenance: formalization of a published result. Source: arXiv:2612.01633 Section 2.1

For bidders with preordered signal spaces, the expected allocation of bidder i at signal profile s under a universally truthful mechanism M is the sum over lottery states m of the probability of m times 1 if M allocates to i in state m at profile s, and 0 otherwise.
-/

/-- The expected allocation probability of bidder i at profile s under a universally truthful mechanism. -/
def universally_truthful_expected_alloc
    {ι : Type*} [DecidableEq ι] {S : ι → Type*} [∀ i, Preorder (S i)]
    (M : UniversallyTruthfulMechanism ι S) (i : ι) (s : (k : ι) → S k) : ℝ := @Finset.sum M.State ℝ _ (@Finset.univ M.State M.fintypeState)
    (fun m => M.prob m * (if M.alloc m s = some i then 1 else 0))
