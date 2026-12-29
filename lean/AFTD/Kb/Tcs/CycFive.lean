import AFTD.Prelude

/-!
# cyc_five

Topic: combinatorics   Node: 7215cc515cf5

Provenance: helper lemma. step towards op_4202_regular_tournament_five_realizability

The successor of the index i : Fin 5 by k steps modulo 5: cyc_five i k = (i + k) % 5.
-/

/-- The index i shifted by k positions in the cyclic order on Fin 5. -/
def cyc_five (i : Fin 5) (k : ℕ) : Fin 5 := ⟨(i.val + k) % 5, Nat.mod_lt _ (by omega)⟩
