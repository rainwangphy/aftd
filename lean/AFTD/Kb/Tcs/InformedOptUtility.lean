import AFTD.Prelude
import AFTD.Kb.Tcs.ProphetInstance
import AFTD.Kb.Tcs.InformedBackwardInduction

/-!
# informedOptUtility

Topic: online_algorithms   Node: ca40aec2384d

Provenance: formalization of a published result. Source: arXiv:2612.18802, Sec. 1.1

For an instance inst : ProphetInstance n, permutation σ, and utility u, informedOptUtility inst σ u is the backward induction value informedBackwardInduction inst σ u n.
-/

/-- The optimal expected utility of the informed dynamic program. -/
noncomputable def informedOptUtility {n : ℕ} (inst : ProphetInstance n)
    (σ : Equiv.Perm (Fin n)) (u : NNReal → NNReal) : ℝ := informedBackwardInduction inst σ u n
