import AFTD.Prelude

/-!
# odd_order_s3_form_c

Topic: combinatorics   Node: 748db922e458

Provenance: formalization of a published result. Source: arXiv:2612.28583 Definition 1.2

Given natural numbers n, m, and k with [NeZero n], odd_order_s3_form_c n m k is the finite set of triangles (Finset (Finset (ZMod n))) given by ears ∪ (matching \ {deleted_page}) ∪ u0 ∪ u1 ∪ {e_k, e_k1}, where ears is all {i, i + 1, i + 2} for i : ZMod n; matching is the union over j in [1, m - 1] of all {i, i + 1, q} for i = (2 * j + 1 : ZMod n) and q : ZMod n ∉ {i - 1, i, i + 1, i + 2}; deleted_page is {(k : ZMod n), (k + 1 : ZMod n), 1}; u0 is all {0, 1, (q : ZMod n)} for q in [k + 1, n - 2]; u1 is all {1, 2, (q : ZMod n)} for q in [4, k]; e_k is {0, 2, (k : ZMod n)}; and e_k1 is {0, 2, (k + 1 : ZMod n)}.
-/

/-- Form C (double exchange) family of triangles for odd parameter k ∈ [5, n - 4]. -/
def odd_order_s3_form_c (n m k : ℕ) [NeZero n] : Finset (Finset (ZMod n)) :=
  let ears := Finset.image (fun (i : ZMod n) ↦ ({i, i + 1, i + 2} : Finset (ZMod n))) Finset.univ
  let matching := (Finset.Icc 1 (m - 1)).biUnion fun j ↦
    let i : ZMod n := (2 * j + 1 : ℕ)
    Finset.image (fun q : ZMod n ↦ ({i, i + 1, q} : Finset (ZMod n)))
      (Finset.filter (fun q : ZMod n ↦ q ∉ ({i - 1, i, i + 1, i + 2} : Finset (ZMod n))) Finset.univ)
  let u0 := Finset.image (fun q : ℕ ↦ ({(0 : ZMod n), 1, (q : ZMod n)} : Finset (ZMod n))) (Finset.Icc (k + 1) (n - 2))
  let u1 := Finset.image (fun q : ℕ ↦ ({(1 : ZMod n), 2, (q : ZMod n)} : Finset (ZMod n))) (Finset.Icc 4 k)
  let deleted_page : Finset (ZMod n) := {(k : ZMod n), (k + 1 : ZMod n), 1}
  let e_k : Finset (ZMod n) := {0, 2, (k : ZMod n)}
  let e_k1 : Finset (ZMod n) := {0, 2, (k + 1 : ZMod n)}
  ears ∪ (matching \ {deleted_page}) ∪ u0 ∪ u1 ∪ {e_k, e_k1}
