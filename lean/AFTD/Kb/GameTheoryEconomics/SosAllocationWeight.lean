import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.InterdependentBaseline

/-!
# sos_allocation_weight

Topic: mechanism_design   Node: d08762acb6b8

Provenance: formalization of a published result. Source: arXiv:2612.01633 Equation (7)

The allocation weight w_i(s) of bidder i at profile s, defined as c * v_i(s) - (c - 1) * b_i(s), where b_i(s) is the own-minimum baseline.
-/

/-- The allocation weight w_i(s) = c * v_i(s) - (c - 1) * b_i(s). -/
def sos_allocation_weight {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ i, Preorder (S i)] [∀ i, OrderBot (S i)]
    (c : ℝ) (v : ι → ((k : ι) → S k) → ℝ) (i : ι) (s : (k : ι) → S k) : ℝ := c * v i s - (c - 1) * interdependent_baseline v i s
