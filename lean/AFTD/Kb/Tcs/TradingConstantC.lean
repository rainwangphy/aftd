import AFTD.Prelude
import AFTD.Kb.Tcs.TauCovering
import AFTD.Kb.Tcs.IncidenceVector

/-!
# trading_constant_C

Topic: online_algorithms   Node: 7e7b7e7262b4

Provenance: formalization of a published result. Source: arXiv:2612.39816, Section 2, line 131

For an implicit natural number m and families ℱ, 𝒢 : Finset (Finset (Fin m)), trading_constant_C ℱ 𝒢 is the supremum over all T in 𝒢 of tau_covering ℱ (fun i => 1 + incidence_vector T i).
-/

/-- The trading prophet constant C = max_{T ∈ G} tau_F(1 + 1_T). -/
noncomputable def trading_constant_C {m : ℕ} (ℱ 𝒢 : Finset (Finset (Fin m))) : ℝ :=
  sSup { c : ℝ | ∃ T ∈ 𝒢, c = tau_covering ℱ (fun i => 1 + (incidence_vector T : Fin m → ℝ) i) }
