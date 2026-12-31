import AFTD.Prelude

/-!
# sfdm_good

Topic: fair_division   Node: d64cd769844e

Provenance: helper lemma. step towards op_4761_partial_two_agents

In a pairing of 2k goods into consecutive pairs, `sfdm_good j ε` is the good of pair `j` with offset `ε` (0 or 1), i.e. good number 2j + ε.
-/

/-- The two goods of the j-th consecutive pair, indexed by an offset in Fin 2. -/
def sfdm_good {k : ℕ} (j : Fin k) (ε : Fin 2) : Fin (2*k) := ⟨2 * j.val + ε.val, by omega⟩
