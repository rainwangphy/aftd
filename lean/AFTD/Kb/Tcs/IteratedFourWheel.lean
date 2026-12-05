import AFTD.Prelude

/-!
# iterated_four_wheel

Topic: combinatorics   Node: 489e20a3fe52

Provenance: formalization of a published result. Source: arXiv:2612.06072 after Theorem 1

For any natural number n : ℕ, the iterated 4-wheel graph iterated_four_wheel n is the simple graph with vertex set Option (ZMod 4 × Fin n) (with hub vertex none), where u and v are adjacent if and only if: (1) one vertex is none and the other is some (i, j) with j.val = 0; or (2) both vertices are some (i1, j1) and some (i2, j2) with either j1 = j2 and (i1 - i2 = 1 ∨ i2 - i1 = 1), or i1 = i2 and (j1.val + 1 = j2.val ∨ j2.val + 1 = j1.val); and none is not adjacent to none.
-/

/-- The n-th iterated 4-wheel graph W_{4,n} on vertices Option (ZMod 4 × Fin n). -/
def iterated_four_wheel (n : ℕ) : SimpleGraph (Option (ZMod 4 × Fin n)) where
  Adj u v :=
    match u, v with
    | none, some (_, j) => j.val = 0
    | some (_, j), none => j.val = 0
    | some (i1, j1), some (i2, j2) =>
      (j1 = j2 ∧ (i1 - i2 = 1 ∨ i2 - i1 = 1)) ∨
      (i1 = i2 ∧ (j1.val + 1 = j2.val ∨ j2.val + 1 = j1.val))
    | none, none => False
  symm := ⟨by
    intro u v h
    rcases u with _ | ⟨i1, j1⟩ <;> rcases v with _ | ⟨i2, j2⟩
    · contradiction
    · exact h
    · exact h
    · rcases h with ⟨hj, hi⟩ | ⟨hi, hj⟩
      · left; refine ⟨hj.symm, ?_⟩; tauto
      · right; refine ⟨hi.symm, ?_⟩; tauto⟩
  loopless := ⟨by
    intro u h
    rcases u with _ | ⟨i, j⟩
    · contradiction
    · rcases h with ⟨_, hi⟩ | ⟨_, hj⟩
      · revert i; decide
      · omega⟩
