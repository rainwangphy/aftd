import AFTD.Prelude
import AFTD.Kb.Tcs.CosetEntropy
import AFTD.Kb.Tcs.SymOrth
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.F

/-!
# receiver_divergence

Topic: information   Node: 20f26600c322

Provenance: formalization of a published result. Source: arXiv:2612.27233 Prop IV.1

The receiver relative entropy D_B = m * Real.log 2 - H(E mod S^⟂) for a stabilizer code S of rank m under depolarizing noise q.
-/

/-- Receiver relative entropy D_B = m * Real.log 2 - H(E mod S^⟂) for a stabilizer code S. -/
noncomputable def receiver_divergence {n : ℕ} (q : ℝ) (S : Submodule (F 2) (V n 2)) : ℝ :=
  (Module.finrank (F 2) S : ℝ) * Real.log 2 - coset_entropy q (sym_orth S)
