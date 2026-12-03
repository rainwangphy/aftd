import AFTD.Prelude

/-!
# cut_chain_one_antipodal_bead

Topic: graphs   Node: 5cd342634acf

Provenance: helper lemma. Explicit one-bead path family for the internal-cycle case of arXiv:2612.00029, Conjecture 1.

On Fin n, use c indexed spine vertices with end gadgets of sizes a and b as in cut_chain_graph, replace the edge p to p+1 by a k-cycle whose marked vertices are antipodal, and symmetrize the listed edges. Parameters outside the natural chain range follow truncated natural arithmetic.
-/

def cut_chain_one_antipodal_bead (n c a b k p : ℕ) : SimpleGraph (Fin n) := by
  let side (r start size u v : ℕ) : Prop :=
    start ≤ v ∧ v + 1 < start + size ∧
    ((u = r ∧ (size ≤ 3 ∨ v = start ∨ v + 2 = start + size)) ∨
      (4 ≤ size ∧ start ≤ u ∧ u + 1 = v))
  let vertex (j : ℕ) : ℕ :=
    if j=0 then p else if j=k/2 then p+1 else
      c+a+b-2+(j-1)-(if k/2<j then 1 else 0)
  exact SimpleGraph.fromRel fun u v =>
    (u.val + 1 = v.val ∧ v.val < c ∧ u.val ≠ p) ∨
    side 0 c a u.val v.val ∨ side (c-1) (c+a-1) b u.val v.val ∨
    (∃ j : Fin k, u.val = vertex j.val ∧ v.val = vertex ((j.val+1)%k))
