import AFTD.Prelude
import AFTD.Kb.Tcs.ProphetInstance

/-!
# prophetExpectedUtility

Topic: online_algorithms   Node: 89d307f047b5

Provenance: formalization of a published result. Source: arXiv:2612.18802, Sec. 1.1

For n > 0, an instance inst : ProphetInstance n, and a utility u : NNReal → NNReal, prophetExpectedUtility hn inst u is the integral over inst.Ω with respect to inst.P of (u (Finset.univ.sup' Finset.univ_nonempty (fun i => inst.X i ω)) : ℝ).
-/

/-- The expected utility of the offline prophet maximum. -/
noncomputable def prophetExpectedUtility {n : ℕ} (hn : 0 < n) (inst : ProphetInstance n)
    (u : NNReal → NNReal) : ℝ := letI := inst.meas
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  ∫ ω, (u (Finset.univ.sup' Finset.univ_nonempty (fun i => inst.X i ω)) : ℝ) ∂inst.P
