import AFTD.Prelude
import AFTD.Kb.Tcs.OAWInstance
import AFTD.Kb.Tcs.AdwordsRevenue

/-!
# adwords_opt

Topic: online_algorithms   Node: bd093930a206

Provenance: formalization of a published result. Source: arXiv:2611.35945 Section 1.1

The offline optimum OPT(I) is the supremum of revenues over all feasible allocations, where an allocation is feasible if every assigned advertiser is eligible and total spend at each advertiser does not exceed its budget.
-/

/-- The offline optimal revenue of an AdWords instance. -/
noncomputable def adwords_opt {n m : ℕ} (I : OAWInstance n m) : ℝ := sSup { r : ℝ | ∃ M : Fin m → Option (Fin n),
    (∀ j i, M j = some i → i ∈ I.E j) ∧
    (∀ i, (∑ j, if M j = some i then I.b i j else 0) ≤ I.B i) ∧
    adwords_revenue I M = r }
