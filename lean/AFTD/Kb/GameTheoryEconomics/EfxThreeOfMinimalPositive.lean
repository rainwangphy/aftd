import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicEssentialPivot
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle

/-!
# efx_three_of_minimal_positive

Topic: fair_division   Node: 68b053d102f9

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Use the critical conflict of arXiv:2604.18216 Section 5 with a refinement by minimal supports. A condition on only one of the three valuations suffices for ordinary EFX.

For three monotone valuations a,b,c on any finite number of goods, an ordinary EFX partition exists if every bundle Q for which every single deletion strictly lowers its value to a has all of those deletions worth exactly the empty-set value to a.
-/

open EpistemicTriple EpistemicSupport Finset

theorem efx_three_of_minimal_positive {m : ℕ} (a b c : Row m)
    (ha : is_monotone_valuation a) (hb : is_monotone_valuation b)
    (hc : is_monotone_valuation c)
    (h : ∀ Q, (∀ g ∈ Q, a (Q.erase g) < a Q) → ∀ g ∈ Q, a (Q.erase g) = a ∅) :
    Exact a b c := by
  by_contra no
  obtain ⟨Q,H,K,_,_,_,_,_,_,_,_,_,_,_,_,u,⟨g,hg,l⟩,_⟩ :=
    epistemic_essential_pivot a b c ha hb hc no
  exact l.not_ge ((h Q u g hg).le.trans (ha.2 _ _ (empty_subset _)))
