import AFTD.Prelude

/-!
# is_two_row_mdp_encoder

Topic: information   Node: 8ab644f8b6e3

Provenance: formalization of a published result. Source: arXiv:2612.26570 Section II, Lemma II.1 and the sliding generator definition of column distance, specialized to a two-row generator with both row degrees one and n ≥ 5. Theorem V.3 uses this case.

Given a field K with decidable equality, an implicit natural n and 2 by n matrices A,B over K, the predicate is_two_row_mdp_encoder A B is the following conjunction. Require n ≥ 5. There must exist an n by 2 polynomial matrix R with G R equal to the 2 by 2 identity, where G has entries Aᵢⱼ + Bᵢⱼ D. Each row degree νᵢ (supremum of natural degrees over all columns j) equals one, the two functions j ↦ Bᵢⱼ indexed by i in Fin 2 are linearly independent over K, the sum of νᵢ equals two and their supremum equals one. The set of Hamming weights of the vectors j ↦ a A₀ⱼ+b A₁ⱼ over all a,b in K with a ≠ 0 or b ≠ 0 has least element n−1. For the same range of a,b and arbitrary d,e in K the least sum of that weight and the Hamming weight of j ↦ a B₀ⱼ+b B₁ⱼ+d A₀ⱼ+e A₁ⱼ is 2n−3. Both minima require attainment.
-/

def is_two_row_mdp_encoder {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (A B : Matrix (Fin 2) (Fin n) K) : Prop :=
  let G : Matrix (Fin 2) (Fin n) (Polynomial K) := Matrix.of fun i j =>
    Polynomial.C (A i j) + Polynomial.C (B i j) * Polynomial.X
  let ν (i : Fin 2) := Finset.univ.sup (fun j => (G i j).natDegree)
  let w₀ (a b : K) := hammingNorm (fun j => a * A 0 j + b * A 1 j)
  let w₁ (a b d e : K) := hammingNorm
    (fun j => a * B 0 j + b * B 1 j + (d * A 0 j + e * A 1 j))
  5 ≤ n ∧ (∃ R : Matrix (Fin n) (Fin 2) (Polynomial K), G * R = 1) ∧
    (∀ i, ν i = 1) ∧ LinearIndependent K (fun i : Fin 2 => fun j : Fin n => B i j) ∧
    (∑ i, ν i) = 2 ∧ Finset.univ.sup ν = 1 ∧
    IsLeast {w | ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ w = w₀ a b} (n-1) ∧
    IsLeast {w | ∃ a b d e : K, (a ≠ 0 ∨ b ≠ 0) ∧ w = w₀ a b + w₁ a b d e} (2*n-3)
