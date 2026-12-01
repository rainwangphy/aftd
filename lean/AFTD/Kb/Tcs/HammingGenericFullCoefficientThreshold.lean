import AFTD.Prelude

/-!
# hamming_generic_full_coefficient_threshold

Topic: combinatorics   Node: 00e7aae7082a

Provenance: helper lemma. https://arxiv.org/html/2607.17261v1, Section 3, full-degree characteristic-two coefficient

For a finite coordinate set I, the sum over injections from d generators to coordinates of the corresponding generic squarefree monomials is zero over the two-element field exactly when I has fewer than d elements.
-/

theorem hamming_generic_full_coefficient_threshold
    (I : Type*) [Fintype I] [DecidableEq I] (d : ℕ) :
    (∑ f : (Fin d ↪ I), ∏ j : Fin d,
      MvPolynomial.X (f j, j) : MvPolynomial (I × Fin d) (ZMod 2)) = 0 ↔
      Fintype.card I < d := by
  classical
  have hne (f₀ : Fin d ↪ I) :
      (∑ f : (Fin d ↪ I), ∏ j : Fin d,
        MvPolynomial.X (f j, j) : MvPolynomial (I × Fin d) (ZMod 2)) ≠ 0 := by
    let t : I × Fin d → ZMod 2 := fun p => if p.1 = f₀ p.2 then 1 else 0
    have heval : MvPolynomial.eval t
        (∑ f : (Fin d ↪ I), ∏ j : Fin d,
          MvPolynomial.X (f j, j) : MvPolynomial (I × Fin d) (ZMod 2)) = 1 := by
      simp only [map_sum, map_prod, MvPolynomial.eval_X]
      change (∑ f : (Fin d ↪ I), ∏ j : Fin d,
        if f j = f₀ j then (1 : ZMod 2) else 0) = 1
      have heq : (∏ j : Fin d, if f₀ j = f₀ j then (1 : ZMod 2) else 0) = 1 := by simp
      conv_rhs => rw [← heq]
      apply Finset.sum_eq_single f₀
      · intro f hf hdiff
        have hex : ∃ j, f j ≠ f₀ j := by
          by_contra h
          apply hdiff
          ext j
          by_contra hj
          exact h ⟨j, hj⟩
        obtain ⟨j, hj⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      · intro h
        exact (h (Finset.mem_univ f₀)).elim
    intro hzero
    have h := congrArg (MvPolynomial.eval t) hzero
    rw [heval, map_zero] at h
    exact one_ne_zero h
  constructor
  · intro h
    by_contra hcard
    have hle : Fintype.card (Fin d) ≤ Fintype.card I := by
      simpa using Nat.le_of_not_gt hcard
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
    exact hne f h
  · intro hcard
    apply Finset.sum_eq_zero
    intro f hf
    have hle := Fintype.card_le_of_embedding f
    simp only [Fintype.card_fin] at hle
    omega
