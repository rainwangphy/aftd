import AFTD.Prelude
import AFTD.Kb.Tcs.CosetEntropy
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.F

/-!
# environment_divergence

Topic: information   Node: d8cbc982d808

Provenance: formalization of a published result. Source: arXiv:2612.27233 Prop IV.1

The environment relative entropy D_E = H(E | E mod S) = H(E) - H(E mod S) for a stabilizer code S under depolarizing noise q.
-/

/-- Environment relative entropy D_E = H(E | E mod S) for a stabilizer code S. -/
noncomputable def environment_divergence {n : ℕ} (q : ℝ) (S : Submodule (F 2) (V n 2)) : ℝ :=
  coset_entropy q (⊥ : Submodule (F 2) (V n 2)) - coset_entropy q S
