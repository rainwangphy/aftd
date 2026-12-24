import AFTD.Prelude

/-!
# op_4345_dihedral_eight_mirror_check

Topic: combinatorics   Node: 95e1fc619f24

Provenance: helper lemma. step towards op_4345_faithful_split_metacyclic_conjecture

A computable Boolean check that is `true` iff every weakly-increasing 5-term list over the 8 elements of `DihedralGroup 4` (i.e. every multiset of cardinality 5 over the dihedral group of order 8, which is the split metacyclic group C_4 ⋊_inversion C_2) contains a non-empty sub-list of length at most 4 admitting an ordering with product 1.
-/

/-- Computable mirror of the n = 4, m = 2 avoidance question: does every multiset of size 5 over DihedralGroup 4 have a non-empty product-one sub-multiset of size at most 4? Elaborated as a `Bool` so kernel `decide` can settle it (no `native_decide`). -/
def op_4345_dihedral_eight_mirror_check : Bool :=  let rec sublists : List (DihedralGroup 4) → List (List (DihedralGroup 4))
    | [] => [[]]
    | x :: xs => let r := sublists xs; r ++ r.map (fun l => x :: l)
  let rec insertions (a : DihedralGroup 4) :
      List (DihedralGroup 4) → List (List (DihedralGroup 4))
    | [] => [[a]]
    | y :: ys => (a :: y :: ys) :: (insertions a ys).map (fun l => y :: l)
  let rec perms : List (DihedralGroup 4) → List (List (DihedralGroup 4))
    | [] => [[]]
    | x :: xs => (perms xs).flatMap (insertions x)
  let elems : List (DihedralGroup 4) :=
    (List.finRange 4).map (fun i => DihedralGroup.r ((i : ℕ) : ZMod 4)) ++
    (List.finRange 4).map (fun i => DihedralGroup.sr ((i : ℕ) : ZMod 4))
  let rec weakIncFrom (i : Fin 8) : ℕ → List (List (Fin 8))
    | 0 => [[]]
    | k + 1 => (List.finRange 8).flatMap (fun j =>
        if i ≤ j then (weakIncFrom j k).map (fun l => j :: l) else [])
  (weakIncFrom 0 5).all (fun idx =>
    let l := idx.map (fun i => elems.get i)
    (sublists l).any (fun t =>
      (!t.isEmpty) && decide (t.length ≤ 4) &&
        (perms t).any (fun p => decide (p.prod = 1))))
