import AFTD.Prelude

/-!
# bipartite_part_sign

Topic: graphs   Node: 4f5bb1559e66

Provenance: helper lemma. step towards op_4144_completion_hadamard_inverse_nullity_one

The bipartite part sign of a vertex of Fin n ⊕ Fin n: +1 on the left part (Sum.inl) and -1 on the right part (Sum.inr).
-/

/-- Sign function +1 on Sum.inl and -1 on Sum.inr, used to write the bipartite scaling matrix. -/
def bipartite_part_sign (n : ℕ) : Fin n ⊕ Fin n → ℝ := fun v => match v with
  | Sum.inl _ => (1 : ℝ)
  | Sum.inr _ => (-1 : ℝ)
