import AFTD.Prelude

/-!
# three_token_cycle_residue_indep

Topic: graphs   Node: bc0e8ddb0bf2

Provenance: helper lemma. step towards odd_cycle_three_token_independence_conjecture

A set S of residues mod n is residue-independent when no two of its elements differ by 1 or by -1, i.e. S contains no edge of the cycle C_n on the residue group ZMod n.
-/

/-- Independence of a residue set in the cycle C_n on ZMod n: no two elements differ by ±1. -/
def three_token_cycle_residue_indep (n : ℕ) (S : Finset (ZMod n)) : Prop := ∀ a ∈ S, ∀ b ∈ S, ¬ (a - b = 1 ∨ b - a = 1)
