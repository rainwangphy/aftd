import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.IsDoublyStochastic
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# rectangle_permutation_rounding_full_interval_exact

Topic: combinatorics   Node: d2632601bfe2

Provenance: helper lemma. arXiv:2612.02393

For every natural number n, every n × n doubly stochastic real matrix A, every permutation π of Fin n, and all c, d : Fin n with c ≤ d, setting I to be the full index set Finset.univ and J = Finset.Icc c d, the number of elements i ∈ I with π(i) ∈ J equals m, where m = ∑ i ∈ I, ∑ j ∈ J, A i j.
-/

/-- For any doubly stochastic matrix and any permutation, full-interval rectangles have exact mass matching and zero deficit. -/
theorem rectangle_permutation_rounding_full_interval_exact
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : is_doubly_stochastic A) (π : Equiv.Perm (Fin n))
    (c d : Fin n) (hcd : c ≤ d) :
    let I := (Finset.univ : Finset (Fin n))
    let J := Finset.Icc c d
    let m := ∑ i ∈ I, ∑ j ∈ J, A i j
    ((I.filter (fun i => π i ∈ J)).card : ℝ) = m := by
  dsimp only
  set J : Finset (Fin n) := Finset.Icc c d
  have hcard : ((Finset.univ.filter (fun i => π i ∈ J)).card : ℝ) = (J.card : ℝ) := by
    norm_cast
    rw [← Finset.card_map (f := π.toEmbedding)]
    congr 1
    ext j
    simp
  have hm : (∑ i : Fin n, ∑ j ∈ J, A i j) = (J.card : ℝ) := by
    rw [show (∑ i : Fin n, ∑ j ∈ J, A i j) = ∑ j ∈ J, ∑ i : Fin n, A i j from
      Finset.sum_comm]
    simp [hA.2.2]
  rw [hcard, hm]
