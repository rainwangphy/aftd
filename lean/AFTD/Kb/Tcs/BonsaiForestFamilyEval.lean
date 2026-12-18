import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiForestFamily
import AFTD.Kb.Tcs.BonsaiForestTransform

/-!
# bonsai_forest_family_eval

Topic: combinatorics   Node: 83085cd720b5

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 and the hook formulation of Corollary 7.7. Used for reconstruction under repeated forest grafting with a fixed background.

Evaluation of the coefficients of the symbolic forest family at any real z gives the forest transform at z.
-/

open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

theorem bonsai_forest_family_eval {n : ℕ} (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (z : ℝ) :
    (bonsai_forest_family A U).map (Polynomial.evalRingHom z) = bonsai_forest_transform A U z := by
  classical
  simp [bonsai_forest_family,bonsai_forest_transform,Polynomial.map_sum]
