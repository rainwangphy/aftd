import AFTD.Prelude
import AFTD.Kb.Tcs.BipartitePrepareEightEndpoints

/-!
# bipartite_prepare_eight_at_0_5

Topic: graphs   Node: e877fd884164

Provenance: helper lemma. Finite check in the eight-cycle obstruction to a prepared three-edge exchange for OP-3897. Experiment 88458.

At initial endpoint (0,5) every admissible switch covering an old hole passes the finite test for four forced unused cells.
-/

set_option synthInstance.maxSize 8000 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4200000 in
theorem bipartite_prepare_eight_at_0_5 : ∀ a b : EightCycleTrap.T, a.val = (0,5) → EightCycleTrap.lab a b ∈ EightCycleTrap.H → EightCycleTrap.ok a b = true →
    ∀ p, p ≠ b → EightCycleTrap.old a p = true →
    ∀ c, c ≠ a → c ≠ b → EightCycleTrap.ok p c = true →
    ∀ q, q ≠ a → q ≠ p → EightCycleTrap.old b q = true →
    ∀ r, EightCycleTrap.old c r = true → EightCycleTrap.ok q r = true →
      (c = q → r = b) → (c ≠ q → r ≠ a ∧ r ≠ b ∧ r ≠ p ∧ r ≠ q) →
      EightCycleTrap.pass a b p c q r = true := by decide +kernel
