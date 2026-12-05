import AFTD.Prelude

/-!
# not_contention_resolution_pairwise_one

Topic: online_algorithms   Node: 7db83a00e01c

Provenance: original. Related work: refutes `contention_resolution_pairwise_one`

The statement `contention_resolution_pairwise_one` is false: The minimax definition quantifies over all `x : Fin n → ℝ` satisfying only `0 ≤ x i`, `x i ≤ 1`, `∑ x i ≤ k` — it does NOT require `x i > 0`. Taking `n = 1` and `x ≡ 0` (the all-zero vector, admissible since `∑ i, x i = 0 ≤ 1`) makes the innermost set

  { (∑ R, D R * ∑_{S ∋ i} sel R S) / x i | D, hD, (i : Fin n), 0 < x i }

empty, because the side condition `0 < x i` is unsatisfiable. In `ℝ`, `sInf ∅ = 0`. Hence for that `x` (and every selector `sel`), the `sSup` over selectors equals `0`, so `0` belongs to the outermost set over `(n, x)`, giving `contention_resolution_value 2 1 ≤ 0`, contradicting `= 1/2`.

(Note the value is in fact `0`, not `1/2`: `Real.sInf_of_not_bddBelow`/`csInf_le` gave `≤ 0`, and the definition is a genuine sInf. Either way `≠ 1/2`.)

This is a formalization defect, not a false mathematical claim: the intended statement (arXiv:2612.01408) is about the nondegenerate regime where all `x i > 0` (indeed where `0 < x i < 1`), and there the value is the paper's `1/2`. Fixing it means adding `∀ i, 0 < x i` (or the paper's strict side conditions) to the hypothesis `_hx`, or restricting the outer `sInf` to `x` with `∑ x i = k` / `0 < x i`.

What would allow a retry: amend the statement so the outer quantifier carries `∀ i, 0 < x i` (equivalently, drop `x ≡ 0` from the admissible set). Under that amendment the `1/2` claim is a genuine, non-vacuous content and the degenerate escape route disappears. Also note that, even then, proving `= 1/2` requires non-trivial content: the upper bound `≤ 1/2` is `Real.sSup_le`-plus-`Real.sInf_le` style work, while the lower bound `≥ 1/2` needs the actual minimax duality of the paper, which currently has no Mathlib formalization.
-/

theorem not_contention_resolution_pairwise_one : ¬ (
    let contention_resolution_value : ℕ → ℕ → ℝ := fun t k =>
      sInf { sSup { sInf { (∑ R : Finset (Fin n), ENNReal.toReal (D R) *
                ENNReal.toReal (∑ S ∈ Finset.univ.filter (i ∈ ·), sel R S)) / x i |
              (D : PMF (Finset (Fin n)))
              (_hD : ∀ J : Finset (Fin n), J.card ≤ t →
                (∑ R ∈ Finset.univ.filter (J ⊆ ·), D R) = ENNReal.ofReal (∏ j ∈ J, x j))
              (i : Fin n) (_hi : 0 < x i) } |
            (sel : Finset (Fin n) → PMF (Finset (Fin n)))
            (_hsel : ∀ R S, S ∈ (sel R).support → S ⊆ R ∧ S.card ≤ k) } |
        (n : ℕ) (_hn : k ≤ n) (x : Fin n → ℝ)
        (_hx : (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1) ∧ (∑ i, x i ≤ (k : ℝ))) }
    contention_resolution_value 2 1 = 1 / 2
) := by
  dsimp only
  set S : Set ℝ :=
    { x : ℝ | ∃ n,
        ∃ (_ : 1 ≤ n),
          ∃ x_1 : Fin n → ℝ,
            ∃ (_hx : (∀ i, 0 ≤ x_1 i) ∧ (∀ i, x_1 i ≤ 1) ∧ (∑ i, x_1 i) ≤ ((1:ℕ) : ℝ)),
              sSup
                { y : ℝ | ∃ sel : Finset (Fin n) → PMF (Finset (Fin n)),
                    ∃ (_hsel : ∀ R S, S ∈ (sel R).support → S ⊆ R ∧ S.card ≤ 1),
                      sInf
                        { z : ℝ | ∃ D : PMF (Finset (Fin n)),
                            ∃ (_hD : ∀ J : Finset (Fin n), J.card ≤ 2 →
                              (∑ R ∈ Finset.univ.filter (J ⊆ ·), D R) =
                                ENNReal.ofReal (∏ j ∈ J, x_1 j)),
                              ∃ i : Fin n,
                                ∃ (_hi : 0 < x_1 i),
                                  (∑ R : Finset (Fin n), ENNReal.toReal (D R) *
                                    ENNReal.toReal (∑ S ∈ Finset.univ.filter (i ∈ ·), sel R S)) /
                                      x_1 i = z } = y } = x }
  intro h
  have hle : sInf S ≤ 0 := by
    by_cases hb : BddBelow S
    · have hmem : (sSup
          { y : ℝ | ∃ sel : Finset (Fin 1) → PMF (Finset (Fin 1)),
              ∃ (_hsel : ∀ R S, S ∈ (sel R).support → S ⊆ R ∧ S.card ≤ 1),
                sInf
                  { z : ℝ | ∃ D : PMF (Finset (Fin 1)),
                      ∃ (_hD : ∀ J : Finset (Fin 1), J.card ≤ 2 →
                        (∑ R ∈ Finset.univ.filter (J ⊆ ·), D R) =
                          ENNReal.ofReal (∏ j ∈ J, (fun _ : Fin 1 => (0:ℝ)) j)),
                        ∃ i : Fin 1,
                          ∃ (_hi : 0 < (fun _ : Fin 1 => (0:ℝ)) i),
                            (∑ R : Finset (Fin 1), ENNReal.toReal (D R) *
                              ENNReal.toReal (∑ S ∈ Finset.univ.filter (i ∈ ·), sel R S)) /
                                (fun _ : Fin 1 => (0:ℝ)) i = z } = y }) ∈ S := by
        exact ⟨1, by norm_num, (fun _ => 0 : Fin 1 → ℝ),
          ⟨by intro i; norm_num, by intro i; norm_num, by simp⟩, rfl⟩
      have hle0 : (sSup
          { y : ℝ | ∃ sel : Finset (Fin 1) → PMF (Finset (Fin 1)),
              ∃ (_hsel : ∀ R S, S ∈ (sel R).support → S ⊆ R ∧ S.card ≤ 1),
                sInf
                  { z : ℝ | ∃ D : PMF (Finset (Fin 1)),
                      ∃ (_hD : ∀ J : Finset (Fin 1), J.card ≤ 2 →
                        (∑ R ∈ Finset.univ.filter (J ⊆ ·), D R) =
                          ENNReal.ofReal (∏ j ∈ J, (fun _ : Fin 1 => (0:ℝ)) j)),
                        ∃ i : Fin 1,
                          ∃ (_hi : 0 < (fun _ : Fin 1 => (0:ℝ)) i),
                            (∑ R : Finset (Fin 1), ENNReal.toReal (D R) *
                              ENNReal.toReal (∑ S ∈ Finset.univ.filter (i ∈ ·), sel R S)) /
                                (fun _ : Fin 1 => (0:ℝ)) i = z } = y }) ≤ 0 := by
        apply Real.sSup_le
        · rintro y ⟨sel, hsel, rfl⟩
          simp
        · norm_num
      exact le_trans (csInf_le hb hmem) hle0
    · rw [Real.sInf_of_not_bddBelow hb]
  linarith
