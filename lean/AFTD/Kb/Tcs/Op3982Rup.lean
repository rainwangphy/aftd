import AFTD.Prelude

/-!
# op_3982_rup

Topic: combinatorics   Node: f2bc2f197d92

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

The repunit with m ones spaced 900 bits apart: the natural number whose packed score fields at offsets 0, 1, ..., m−1 all equal 1.
-/

/-- m ones at bit offsets 0, 900, ..., 900*(m-1): the sum operator on packed score fields. -/
def op_3982_rup (m : ℕ) : ℕ := (List.range m).foldl (fun acc _ => (acc <<< 900) + 1) 0
