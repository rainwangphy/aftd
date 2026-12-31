import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationIsEf1
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# reefx_and_ef1_single_agent

Topic: fair_division   Node: b4d42dd55967

Provenance: helper lemma. arXiv:2612.44756 Sec. 3

For a single agent, the trivial allocation assigning all goods to that agent is always simultaneously envy-free up to one good (EF1) and reverse epistemic EFX (REEFX).
-/

/-- For a single agent, the allocation giving all goods to that agent is trivially EF1 and REEFX. -/
theorem reefx_and_ef1_single_agent (m : ℕ)
    (v : Fin 1 → Finset (Fin m) → ℝ) :
    ∃ σ : Fin m → Fin 1, allocation_is_ef1 v σ ∧ is_reefx_allocation v σ := by
  use fun _ => 0
  constructor
  · intro i j
    have : i = j := Subsingleton.elim i j
    subst this
    left
    exact le_rfl
  · intro r
    use fun _ => 0
    refine ⟨rfl, fun i hi => False.elim (hi (Subsingleton.elim i r))⟩
