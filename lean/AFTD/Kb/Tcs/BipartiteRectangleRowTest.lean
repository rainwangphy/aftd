import AFTD.Prelude

/-!
# bipartite_rectangle_row_test

Topic: graphs   Node: 8b4a7daee0e7

Provenance: helper lemma. OP-3897, arXiv:2612.27174 §4 uses a partition for switches but allows pairs on the same side. Tests a stronger crossing requirement proposed in this campaign. No change to the source theorem.

Suppose a Boolean matrix has a partition into alternating rectangles specified by commuting row and column partner involutions. Suppose each row pair takes opposite bits in column b. Fix a row y and sets of columns U and V. If for each j in U every alternating rectangle on rows y and i with opposite bits in column b and with columns j and k has k in V, then U has at most as many elements as V.
-/

theorem bipartite_rectangle_row_test {m n : ℕ} (A : Fin m → Fin n → Bool)
    (r : Fin m → Fin n → Fin m) (c : Fin m → Fin n → Fin n)
    (cover : ∀ i j, r (r i j) j = i ∧ c i (c i j) = j ∧
      r i (c i j) = r i j ∧ c (r i j) j = c i j ∧
      A (r i j) j ≠ A i j ∧ A i (c i j) ≠ A i j)
    (b : Fin n) (cross : ∀ i j, A (r i j) b ≠ A i b)
    (y : Fin m) (U V : Finset (Fin n))
    (hit : ∀ j ∈ U, ∀ i, A i b ≠ A y b → A i j ≠ A y j →
      ∀ k, A i k ≠ A y k → A y k ≠ A y j → k ∈ V) :
    U.card ≤ V.card := by
  apply Finset.card_le_card_of_injOn (c y)
  · intro j hj
    have h := cover y j
    have f := (cover y (c y j)).2.2.2.2.1
    rw [h.2.2.1] at f
    exact hit j hj (r y j) (cross y j) h.2.2.2.2.1 _ f h.2.2.2.2.2
  · intro j _ k _ e
    exact (cover y j).2.1.symm.trans ((congrArg (c y) e).trans (cover y k).2.1)
