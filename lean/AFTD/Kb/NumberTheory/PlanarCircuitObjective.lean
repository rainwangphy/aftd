import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet

/-!
# planar_circuit_objective

Topic: elementary_number_theory   Node: 02796b759d78

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

The signed cofactor pairing with an integral weight vector on three specified columns of a planar matrix.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

open Multiset

def planar_circuit_objective {n : ℕ} (P : Fin n → ℤ×ℤ) (w : Fin n → ℤ) (a b i : Fin n) : ℤ :=
  w a*davenport_det (P b) (P i)+w b*davenport_det (P i) (P a)+w i*davenport_det (P a) (P b)
