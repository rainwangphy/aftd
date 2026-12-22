import AFTD.Prelude
import AFTD.Kb.Tcs.DiatomicPairPredictionDistribution
import AFTD.Kb.Tcs.SternShiftedHankelX
import AFTD.Kb.Tcs.SternShiftedHankelY
import AFTD.Kb.Tcs.SternHankelPairWeight

/-!
# shifted_hankel_distribution_of_diatomic_prediction

Topic: combinatorics   Node: 959e76c97747

Provenance: helper lemma. Helper for stern_shifted_hankel_pair_base_distribution, OP-3911. The shift-one determinants are from arXiv:2612.26228, Section 5.1. The predicted dynamics are from experiments 73230, 73231, 73236, and 73239.

If the normalized shift-one determinant residues (X_k mod 4, Y_k mod 4) equal DyadicPair.prediction k for every k≥1, then the full base distribution estimate with weights w(a,b)/16 and a uniform positive power saving follows.
-/

open DyadicPair in
theorem shifted_hankel_distribution_of_diatomic_prediction
    (law : ∀ k : ℕ, 1 ≤ k →
      (sternShiftedHankelX k % 4, sternShiftedHankelY k % 4) = prediction k) :
    let m : ℤ := 4
    ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (N : ℕ), 1 ≤ N →
        ∀ (a b : ℤ), 0 ≤ a → a < m → 0 ≤ b → b < m →
          |((Finset.filter (fun k => sternShiftedHankelX k ≡ a [ZMOD m] ∧
                                     sternShiftedHankelY k ≡ b [ZMOD m])
              (Finset.Icc 1 N)).card : ℝ) -
           (N : ℝ) * (sternHankelPairWeight a b : ℝ) / (m : ℝ) ^ 2| ≤
          C * (N : ℝ) ^ (1 - δ) := by
  dsimp only
  obtain ⟨C,δ,hC,hδ,lt,h⟩ := diatomic_pair_prediction_distribution
  refine ⟨C,δ,hC,hδ,lt,?_⟩
  intro N hN a b ha ua hb ub
  have e : (Finset.Icc 1 N).filter (fun k => sternShiftedHankelX k ≡ a [ZMOD 4] ∧
                          sternShiftedHankelY k ≡ b [ZMOD 4]) =
      (Finset.Icc 1 N).filter (fun k => prediction k = (a,b)) := by
    apply Finset.filter_congr
    intro k hk
    rw [← law k (Finset.mem_Icc.mp hk).1]
    simp only [Int.ModEq, Int.emod_eq_of_lt ha ua, Int.emod_eq_of_lt hb ub, Prod.mk.injEq]
  rw [e]
  push_cast
  exact h N hN a b ha ua hb ub
