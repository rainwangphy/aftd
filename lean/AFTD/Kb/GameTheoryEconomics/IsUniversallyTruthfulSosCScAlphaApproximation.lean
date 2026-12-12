import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UniversallyTruthfulExpectedAlloc
import AFTD.Kb.GameTheoryEconomics.IsWelfareAlphaApproximation
import AFTD.Kb.GameTheoryEconomics.IsSubmodularOverSignals
import AFTD.Kb.GameTheoryEconomics.IsCSingleCrossing
import AFTD.Kb.GameTheoryEconomics.UniversallyTruthfulMechanism

/-!
# is_universally_truthful_sos_c_sc_alpha_approximation

Topic: mechanism_design   Node: 7a8ed265ac6f

Provenance: formalization of a published result. Source: arXiv:2612.01633 Section 2.1 and Section 7

A universally truthful mechanism M achieves an α-approximation for monotone submodular-over-signals (SOS) valuations satisfying c-single crossing if for every valuation profile v that is nonnegative, coordinate-monotone, SOS, and c-single crossing, the expected allocation rule of M achieves an α-approximation to optimal social welfare for v.
-/

/-- Predicate that a universally truthful mechanism achieves an alpha-approximation for all monotone SOS c-SC valuations. -/
def is_universally_truthful_sos_c_sc_alpha_approximation
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Preorder (S i)]
    (M : UniversallyTruthfulMechanism ι S) (c α : ℝ) : Prop := ∀ (v : ι → ((k : ι) → S k) → ℝ),
    (∀ i s, 0 ≤ v i s) →
    (∀ i, Monotone (v i)) →
    IsSubmodularOverSignals S v →
    IsCSingleCrossing S c v →
    is_welfare_alpha_approximation (universally_truthful_expected_alloc M) v α
