import AFTD.Prelude

/-!
# is_flat_code

Topic: quantum_mechanics   Node: 4c30889ad803

Provenance: original. Related work: knowledgebase

Given natural numbers r, q, m, a family A of m complex r-by-r matrices, and a complex r-by-r matrix P, is_flat_code r q m A P is defined as the proposition that P is Hermitian, P is idempotent (P * P = P), P has rank q, and for every index i in Fin m, P * A i * P = (((P * A i).trace / (q : ℂ)) • P).
-/

/-- A rank-q orthogonal projection that scalar-compresses an observable family. -/
def is_flat_code (r q m : ℕ) (A : Fin m → Matrix (Fin r) (Fin r) ℂ)
    (P : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P ∧ P.rank = q ∧
  ∀ i : Fin m, P * A i * P = (((P * A i).trace / (q : ℂ)) • P)
