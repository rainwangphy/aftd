import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UniformMixedSptLptCompletionTime

/-!
# is_uniform_mixed_spt_lpt_nash_equilibrium

Topic: equilibria   Node: 72fdd55b3d60

Provenance: formalization of a published result. Source: arXiv:2612.13182 Sec. 3.1 Eq. (2)

Given natural numbers n and m, a speed vector s : Fin m → ℝ, a threshold h : ℕ, processing times p : Fin n → ℝ, and a strategy profile σ : Fin n → Fin m, is_uniform_mixed_spt_lpt_nash_equilibrium s h p σ is the proposition that for all jobs j : Fin n and all machines i : Fin m, the completion time of job j under σ is at most its completion time when job j unilaterally switches to machine i (under Function.update σ j i).
-/

/-- Pure Nash equilibrium in a uniform machine scheduling game under mixed SPT-LPT -/
def is_uniform_mixed_spt_lpt_nash_equilibrium {n m : ℕ} (s : Fin m → ℝ) (h : ℕ) (p : Fin n → ℝ)
    (σ : Fin n → Fin m) : Prop := ∀ (j : Fin n) (i : Fin m),
    uniform_mixed_spt_lpt_completion_time s h p σ j ≤
      uniform_mixed_spt_lpt_completion_time s h p (Function.update σ j i) j
