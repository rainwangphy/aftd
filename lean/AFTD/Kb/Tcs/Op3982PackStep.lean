import AFTD.Prelude

/-!
# op_3982_packStep

Topic: combinatorics   Node: 56fbeb05fe9f

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

One packed transfer step: for each 5-letter state k (0..15), the new state 2k receives 47*(old k + old (k+16)), the new state 2k+1 receives 29*(old k + old (k+16)), apart from the two exceptional states k = 6 and k = 1 where the word 34 = 100010 (a hit of B) or 12 = 001100 (a hit of A) shifts the score field by one: in state 6 the B-hit branch is 47*(shift-down of old 6 + old 22) and in state 1 the A-hit branch is 47*(old 1 + shift-up of old 17). All arithmetic is done on packed naturals with 900 bits per score field.
-/

/-- Packed transfer step on 32 packed naturals, 900 bits per score field. -/
def op_3982_packStep (l : List ℕ) : List ℕ := (List.range 16).flatMap (fun k =>
    let a := l.getD k 0
    let b := l.getD (k + 16) 0
    let ab := a + b
    let q0 := if k = 6 then 47 * ((a >>> 900) + b)
              else if k = 1 then 47 * (a + (b <<< 900))
              else 47 * ab
    [q0, 29 * ab])
