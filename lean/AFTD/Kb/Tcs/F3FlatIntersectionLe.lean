import AFTD.Prelude

/-!
# f3_flat_intersection_le

Topic: combinatorics   Node: dffb600f7c2a

Provenance: original. Related work: Intersection constraint for the proposed sharp stability problem following AFTD OP-4857. The subgroup convention is that of f3_rigidity_one_extra.

For natural numbers n, d and k and a finite subset S of the functions from Fin n to ZMod 3, f3_flat_intersection_le S d k means that for every additive subgroup H of this space with cardinality 3^d and every point a of the space, at most k elements x of S satisfy x − a ∈ H.
-/

open Classical in
def f3_flat_intersection_le {n : ℕ} (S : Finset (Fin n → ZMod 3)) (d k : ℕ) : Prop :=
  ∀ H : AddSubgroup (Fin n → ZMod 3), Nat.card H = 3^d →
    ∀ a : Fin n → ZMod 3, (S.filter (fun x => x - a ∈ H)).card ≤ k
