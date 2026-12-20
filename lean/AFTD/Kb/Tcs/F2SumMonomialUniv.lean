import AFTD.Prelude

/-!
# f2_sum_monomial_univ

Topic: combinatorics   Node: be8caf18c17b

Provenance: helper lemma. arXiv:2612.27199, proof of Lemma 3.2

The sum over all x in F_2^n of the product of all coordinates prod_{i in Fin n} x i equals 1 in F_2.
-/

/-- The sum of the full-degree multilinear monomial over F_2^n equals 1. -/
theorem f2_sum_monomial_univ (n : ℕ) : (∑ x : Fin n → ZMod 2, ∏ i : Fin n, x i) = (1 : ZMod 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => ZMod 2))
      (fun p : ZMod 2 × (Fin n → ZMod 2) =>
        ∏ i : Fin (n + 1), (Fin.cons p.1 p.2 : Fin (n + 1) → ZMod 2) i)
      (fun x : Fin (n + 1) → ZMod 2 => ∏ i : Fin (n + 1), x i)]
    · rw [Fintype.sum_prod_type]
      simp_rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      simp_rw [← Finset.mul_sum]
      rw [ih]
      simp
      decide
    · intro p
      rfl
