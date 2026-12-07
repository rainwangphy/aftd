import AFTD.Prelude

/-!
# qrac_clifford_generator

Topic: quantum   Node: 8b3fbb9ba3dc

Provenance: formalization of a published result. Source: arXiv:2612.05055, Section 2.3.1, Eq. (13) and (16)

With n : ℕ and i : Fin n, in this order, returns a complex matrix whose rows and columns are both indexed by Boolean strings Fin n → Bool (type Matrix (Fin n → Bool) (Fin n → Bool) ℂ). Its entry at row y and column x is 0 unless y = Function.update x i (!(x i)), that is, y is x with bit i flipped; in that case the entry is 1 if the number of positions k : Fin n with k < i and x k = true is even, and −1 if that number is odd. This is the operator T_i = Z_1⋯Z_{i−1}X_i, acting by T_i|x⟩ = (−1)^{s_i(x)}|x ⊕ e_i⟩ with s_i(x) the parity of the bits of x before position i.
-/

noncomputable def qrac_clifford_generator (n : ℕ) (i : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := fun y x => if y = Function.update x i (!(x i)) then (if Even (Finset.univ.filter (fun k : Fin n => k < i ∧ x k = true)).card then (1:ℂ) else -1) else 0
