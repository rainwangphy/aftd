import AFTD.Prelude

/-!
# finite_noncut_deletion_card

Topic: graphs   Node: 5146b89b8dd0

Provenance: helper lemma. Rooted cut-vertex counting toward OP-2743, arXiv:2612.00029.

For distinct r and x, the vertices outside C with r restored consist of r, those outside C other than r and x, and x exactly when x is outside C.
-/

theorem finite_noncut_deletion_card
    {V : Type} [Fintype V] [DecidableEq V] (C : Finset V) (r x : V) (hne : r ≠ x) :
    ((Finset.univ : Finset V) \ C.erase r).card =
      1 + ((((Finset.univ : Finset V) \ C).erase r).erase x).card + (if x ∈ C then 0 else 1) := by
  classical
  let S := (((Finset.univ : Finset V) \ C).erase r).erase x
  have hr : r ∉ S := by simp [S]
  have hxS : x ∉ S := by simp [S]
  by_cases hx : x ∈ C
  · have heq : (Finset.univ : Finset V) \ C.erase r = insert r S := by
      ext v
      by_cases hvr : v = r <;> by_cases hvx : v = x <;>
        simp [S, hvr, hvx, hx, hne, Ne.symm hne]
    rw [heq, Finset.card_insert_of_notMem hr]
    simp [hx, S, Nat.add_comm]
  · have hr' : r ∉ insert x S := by simp [hne, hr]
    have heq : (Finset.univ : Finset V) \ C.erase r = insert r (insert x S) := by
      ext v
      by_cases hvr : v = r <;> by_cases hvx : v = x <;>
        simp [S, hvr, hvx, hx, hne, Ne.symm hne]
    rw [heq, Finset.card_insert_of_notMem hr', Finset.card_insert_of_notMem hxS]
    simp [hx, S]
    omega
