import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleThreeRequests
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_three_attained

Topic: fair_division   Node: 5cfd809787f3

Provenance: original. Related work: OP-4146, proposed here. Compare arXiv:2612.31277, Lemma 3.1 and Appendix A, on success relative to the AnyPrice share.

The predicate half_bundle_lottery holds at rate 6/7 for the real request masses half_bundle_three_requests and values v(i,S) equal to the cardinality of S as a real number for all three agents and all subsets of the three goods.
-/

set_option maxHeartbeats 1800000

theorem half_bundle_three_attained :
    half_bundle_lottery (fun _ S => (S.card : ℝ)) half_bundle_three_requests (6/7) := by
  let q : Fin 4 × Fin 3 → ℝ := fun t => ![1/21, 1/21, 1/63, 2/9] t.1
  let B : Fin 4 × Fin 3 → Fin 3 → Finset (Fin 3) := fun t =>
    ![{t.2}, {![1,2,0] t.2}, if t.1 = 3 then ∅ else Finset.univ]
  let A : Fin 4 × Fin 3 → Fin 3 → Finset (Fin 3) := fun t =>
    ![if t.1 = 0 then ∅ else {t.2},
      if t.1 = 1 then ∅ else {![1,2,0] t.2},
      if t.1 = 0 then Finset.univ.erase (![1,2,0] t.2)
      else if t.1 = 1 then Finset.univ.erase t.2 else ∅]
  have q2 : (![1/21, 1/21, 1/63, 2/9] : Fin 4 → ℝ) 2 = 1/63 := rfl
  have q3 : (![1/21, 1/21, 1/63, 2/9] : Fin 4 → ℝ) 3 = 2/9 := rfl
  have r2 : (![1,2,0] : Fin 3 → Fin 3) 2 = 0 := rfl
  refine ⟨Fin 4 × Fin 3, inferInstance, q, B, A, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨k, j⟩
    fin_cases k <;> norm_num [q]
  · norm_num [q, q2, q3, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three]
  · unfold A B
    decide
  · unfold A
    decide
  · intro i S
    have er (j : Fin 3) : (Finset.univ.erase j).card = 2 := by simp
    have casesS : {0} = S ∨ {1} = S ∨ {2} = S ∨ ∅ = S ∨ Finset.univ = S ∨
        ({0} ≠ S ∧ {1} ≠ S ∧ {2} ≠ S ∧ ∅ ≠ S ∧ Finset.univ ≠ S) := by tauto
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals
      rcases casesS with rfl | rfl | rfl | rfl | rfl | ⟨h₀, h₁, h₂, he, hu⟩
      all_goals
        simp +decide [*, q, B, A, Fintype.sum_prod_type, Fin.sum_univ_four,
          Fin.sum_univ_three, half_bundle_three_requests] <;> norm_num
