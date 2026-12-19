import AFTD.Prelude

/-!
# odd_order_s3_form_b

Topic: combinatorics   Node: d41f76ad25df

Provenance: formalization of a published result. Source: arXiv:2612.28583 Definition 1.2

Given natural numbers n, m, and k with [NeZero n], odd_order_s3_form_b n m k is the finite set of triangles (Finset (Finset (ZMod n))) obtained as ((ears ∪ matching ∪ u0 ∪ u1) \ {deleted_page}) ∪ {e_k}, where ears is all {i, i + 1, i + 2} for i : ZMod n; matching is the union over j in [1, m - 1] of all {i, i + 1, q} for i = (2 * j + 1 : ZMod n) and q : ZMod n ∉ {i - 1, i, i + 1, i + 2}; u0 is all {0, 1, (q : ZMod n)} for q in [k, n - 2]; u1 is all {1, 2, (q : ZMod n)} for q in [4, k]; deleted_page is {i, i + 1, 1} for j = (k - 1) / 2 and i = (2 * j + 1 : ZMod n); and e_k is {0, 2, (k : ZMod n)}.
-/

/-- Form B (single exchange) family of triangles for parameter k ∈ [4, n - 2]. -/
def odd_order_s3_form_b (n m k : ℕ) [NeZero n] : Finset (Finset (ZMod n)) :=
  let ears := Finset.image (fun (i : ZMod n) ↦ ({i, i + 1, i + 2} : Finset (ZMod n))) Finset.univ
  let matching := (Finset.Icc 1 (m - 1)).biUnion fun j ↦
    let i : ZMod n := (2 * j + 1 : ℕ)
    Finset.image (fun q : ZMod n ↦ ({i, i + 1, q} : Finset (ZMod n)))
      (Finset.filter (fun q : ZMod n ↦ q ∉ ({i - 1, i, i + 1, i + 2} : Finset (ZMod n))) Finset.univ)
  let u0 := Finset.image (fun q : ℕ ↦ ({(0 : ZMod n), 1, (q : ZMod n)} : Finset (ZMod n))) (Finset.Icc k (n - 2))
  let u1 := Finset.image (fun q : ℕ ↦ ({(1 : ZMod n), 2, (q : ZMod n)} : Finset (ZMod n))) (Finset.Icc 4 k)
  let j := (k - 1) / 2
  let i : ZMod n := (2 * j + 1 : ℕ)
  let deleted_page : Finset (ZMod n) := {i, i + 1, 1}
  let e_k : Finset (ZMod n) := {0, 2, (k : ZMod n)}
  ((ears ∪ matching ∪ u0 ∪ u1) \ {deleted_page}) ∪ {e_k}
