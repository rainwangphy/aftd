import AFTD.Prelude

/-!
# odd_order_s3_form_a

Topic: combinatorics   Node: 8cd490efb42f

Provenance: formalization of a published result. Source: arXiv:2612.28583 Definition 1.2

Given natural numbers n, m, and t with [NeZero n], odd_order_s3_form_a n m t is the finite set of triangles (Finset (Finset (ZMod n))) given by the union of: (1) all ears {i, i + 1, i + 2} for i : ZMod n; (2) the matching book pages, which is the union over natural numbers j from 1 to m - 1 of all triangles {i, i + 1, q} where i = (2 * j + 1 : ZMod n) and q : ZMod n ∉ {i - 1, i, i + 1, i + 2}; (3) core book 0 pages {0, 1, (q : ZMod n)} for natural numbers q from t to n - 2; (4) core book 1 pages {1, 2, (q : ZMod n)} for natural numbers q from 4 to t.
-/

/-- Form A (threshold split) family of triangles for parameter t ∈ [3, n - 1]. -/
def odd_order_s3_form_a (n m t : ℕ) [NeZero n] : Finset (Finset (ZMod n)) :=
  let ears := Finset.image (fun (i : ZMod n) ↦ ({i, i + 1, i + 2} : Finset (ZMod n))) Finset.univ
  let matching := (Finset.Icc 1 (m - 1)).biUnion fun j ↦
    let i : ZMod n := (2 * j + 1 : ℕ)
    Finset.image (fun q : ZMod n ↦ ({i, i + 1, q} : Finset (ZMod n)))
      (Finset.filter (fun q : ZMod n ↦ q ∉ ({i - 1, i, i + 1, i + 2} : Finset (ZMod n))) Finset.univ)
  let u0 := Finset.image (fun q : ℕ ↦ ({(0 : ZMod n), 1, (q : ZMod n)} : Finset (ZMod n))) (Finset.Icc t (n - 2))
  let u1 := Finset.image (fun q : ℕ ↦ ({(1 : ZMod n), 2, (q : ZMod n)} : Finset (ZMod n))) (Finset.Icc 4 t)
  ears ∪ matching ∪ u0 ∪ u1
