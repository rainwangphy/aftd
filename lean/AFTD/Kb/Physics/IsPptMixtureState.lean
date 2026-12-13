import AFTD.Prelude

/-!
# is_ppt_mixture_state

Topic: statistical_mechanics   Node: b98f13a9b5ef

Provenance: formalization of a published result. Source: arXiv:1107.4863, Section V; PRL 106, 190502 (2011)

An n-qubit state M is a PPT mixture if it can be decomposed into a sum of positive semidefinite components that are positive under partial transpose across their respective nontrivial cuts.
-/

/-- A density matrix is a PPT mixture if it is a sum of positive semidefinite operators that are positive under partial transpose across nontrivial bipartitions. -/
def is_ppt_mixture_state (n : ℕ) (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop := open scoped ComplexOrder in
  ∃ (decomp : {A : Finset (Fin n) // A.Nonempty ∧ A ≠ Finset.univ} → Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
    (∀ A, (decomp A).PosSemidef ∧
      Matrix.PosSemidef (fun (x y : Fin n → Bool) =>
        decomp A (fun i => if i ∈ A.val then y i else x i)
                 (fun i => if i ∈ A.val then x i else y i))) ∧
    M = ∑ A, decomp A
