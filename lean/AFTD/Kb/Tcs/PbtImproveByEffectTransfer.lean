import AFTD.Prelude
import AFTD.Kb.Tcs.PbtFreshPgm
import AFTD.Kb.Tcs.PbtEntanglementFidelity
import AFTD.Kb.Tcs.PbtFreshPgmValid
import AFTD.Kb.Tcs.PbtPortSignal

/-!
# pbt_improve_by_effect_transfer

Topic: quantum   Node: fc934975ea40

Provenance: helper lemma. OP-4840, sufficient condition for the optimization part of arXiv:2612.48981 §VIII. Transfer a positive part of one fresh measurement effect to another outcome.

Given positive d, signals Q and different ports i and k, suppose X and the fresh effect at k minus X are positive semidefinite. If the real trace pairing of X with Q i exceeds its pairing with Q k, a valid measurement strictly improves the fidelity for Q over the fresh-pair measurement.
-/

open scoped MatrixOrder ComplexOrder Matrix

theorem pbt_improve_by_effect_transfer {n d : ℕ} (hd : 0 < d)
    (Q : Fin n → PbtOp n d) (i k : Fin n) (hne : i ≠ k) (X : PbtOp n d)
    (hx : X.PosSemidef) (hk : (pbt_fresh_pgm n d k - X).PosSemidef)
    (gain : (Matrix.trace (X * Q k)).re < (Matrix.trace (X * Q i)).re) :
    ∃ L : Fin n → PbtOp n d, (∀ j, (L j).PosSemidef) ∧ (∑ j, L j) = 1 ∧
      pbt_entanglement_fidelity Q (pbt_fresh_pgm n d) < pbt_entanglement_fidelity Q L := by
  let M := pbt_fresh_pgm n d
  obtain ⟨pos, total⟩ := pbt_fresh_pgm_valid (n := n) (d := d) (Nat.zero_lt_of_lt i.isLt)
  let L := fun j => M j + (if j = i then X else 0) - (if j = k then X else 0)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro j
    by_cases h : j = k
    · subst j
      simpa [L,M,hne.symm] using hk
    by_cases e : j = i
    · simpa [L,M,e,hne] using (pos j).add hx
    simpa [L,M,h,e] using pos j
  · simp [L,M,Finset.sum_sub_distrib,Finset.sum_add_distrib,total]
  · unfold pbt_entanglement_fidelity
    apply (div_lt_div_iff_of_pos_right (show (0 : ℝ) < (d : ℝ)^(n+1) by positivity)).2
    have term (j : Fin n) : (Matrix.trace (L j * Q j)).re =
        (Matrix.trace (M j * Q j)).re + (if j = i then (Matrix.trace (X * Q j)).re else 0)
          - (if j = k then (Matrix.trace (X * Q j)).re else 0) := by
      unfold L
      split_ifs <;> simp [Matrix.sub_mul, Matrix.add_mul]
    simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp [M]
    linarith
