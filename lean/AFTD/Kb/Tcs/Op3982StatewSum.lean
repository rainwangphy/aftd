import AFTD.Prelude
import AFTD.Kb.Tcs.Op3982Statew

/-!
# op_3982_statewSum

Topic: combinatorics   Node: 0985a27f792c

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

The transfer-operator form of the witness lead numerator: sum over states and over d in the range (−n, n) of the state weight, taken with sign + for d > 0 and − for d < 0 (all entries with |d| ≥ n vanish by the support lemma).
-/

/-- Signed aggregation of the transfer state at step n − 5: + for positive score, − for negative score. -/
def op_3982_statewSum (n : ℕ) : ℤ := ∑ s : Fin 32, ∑ k : Fin (2 * n + 1),
    let d : ℤ := (k : ℤ) - (n : ℤ)
    if d < 0 then - op_3982_statew (n - 5) s d
    else if 0 < d then op_3982_statew (n - 5) s d else 0
