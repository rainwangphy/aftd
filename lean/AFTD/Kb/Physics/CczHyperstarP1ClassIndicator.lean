import AFTD.Prelude
import AFTD.Kb.Physics.CczHyperstarP1ParityClass

/-!
# ccz_hyperstar_p1_class_indicator

Topic: quantum_mechanics   Node: 9d96fb934631

Provenance: helper lemma. step towards uniform_ccz_hyperstar_randomized_negativity_one

The 0/1 matrix whose (p, c) entry is 1 exactly when p lies in the parity class c; its columns are the indicator functions of the eight parity classes.
-/

/-- Indicator matrix of the parity classes of basis indices. -/
noncomputable def ccz_hyperstar_p1_class_indicator (m : ℕ) : Matrix ((Fin 2 × (Fin m → Fin 2)) × (Fin m → Fin 2)) (Fin 2 × Fin 2 × Fin 2) ℂ := Matrix.of fun p c => if ccz_hyperstar_p1_parity_class m p = c then 1 else 0
