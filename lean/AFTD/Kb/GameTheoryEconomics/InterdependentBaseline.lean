import AFTD.Prelude

/-!
# interdependent_baseline

Topic: mechanism_design   Node: 2de68c3c2f53

Provenance: formalization of a published result. Source: arXiv:2612.01633 Equation (7)

The own-minimum baseline valuation b_i(s) of bidder i at profile s, defined as bidder i's valuation v_i(0_i, s_{-i}) when bidder i's signal is set to its minimum ⊥.
-/

/-- The own-minimum baseline valuation b_i(s) = v_i(0_i, s_{-i}). -/
def interdependent_baseline {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ i, Preorder (S i)] [∀ i, OrderBot (S i)]
    (v : ι → ((k : ι) → S k) → ℝ) (i : ι) (s : (k : ι) → S k) : ℝ := v i (Function.update s i ⊥)
