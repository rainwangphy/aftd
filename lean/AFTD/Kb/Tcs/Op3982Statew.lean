import AFTD.Prelude
import AFTD.Kb.Tcs.Op3982StatewStep
import AFTD.Kb.Tcs.Op3982StatewInit

/-!
# op_3982_statew

Topic: combinatorics   Node: 8e2f5bc524c3

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

The transfer state after k steps: op_3982_statewStep iterated k times on op_3982_statewInit. At step k the state counts words of length 5 + k by (code of last 5 letters, #B − #A).
-/

/-- k-fold iterate of the transfer step from the initial state. -/
def op_3982_statew (k : ℕ) : Fin 32 → ℤ → ℤ := Nat.iterate op_3982_statewStep k op_3982_statewInit
