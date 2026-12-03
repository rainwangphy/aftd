import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cut_vertex_symmetric_terminal_strong_signature

Topic: graphs   Node: 1dfe23ba5d40

Provenance: helper lemma. Arithmetic for terminal-block moves toward arXiv:2612.00029, Conjecture 1.

A symmetric terminal block with two-root count q at least one and a strict half gap satisfies the stronger target-only bound.
-/

theorem cut_vertex_symmetric_terminal_strong_signature
    (h q s : ℤ) (hq : 1 ≤ q) (hstrict : 2*q+1 ≤ h) (hs : s ≤ h-q) :
    s ≤ q*(h-2*q)+1 := by
  have prod : 0 ≤ (q-1)*(h-2*q-1) := mul_nonneg (by omega) (by omega)
  nlinarith
