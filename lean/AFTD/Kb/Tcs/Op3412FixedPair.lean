import AFTD.Prelude

/-!
# op3412_fixed_pair

Topic: combinatorics   Node: 308a614784eb

Provenance: helper lemma. Auxiliary step for OP-3412, arXiv:2612.14000, Question 9.2(b).

Weighted count of alternating 4-sets with the given ordered blue pair x,y. Red blocks i are in index order, with weight w i and the blue vertices beating block i specified by mask i. Setting relaxed drops the condition on the arc from first to last.
-/

def op3412_fixed_pair {n r : ℕ} (w mask : Fin r → ℕ) (relaxed : Bool)
    (x y : Fin n) : ℕ :=
  let beats := fun (b : Fin n) (i : Fin r) => (mask i).testBit b.val
  let red := List.finRange r
  (red.map fun i => (red.map fun j =>
    if i < j then
      let brbr := beats x i && !(beats y i) && beats y j && (relaxed || beats x j)
      let rbrb := !(beats x i) && beats x j && !(beats y j) && (relaxed || !(beats y i))
      if brbr || rbrb then w i * w j else 0
    else 0).sum).sum
