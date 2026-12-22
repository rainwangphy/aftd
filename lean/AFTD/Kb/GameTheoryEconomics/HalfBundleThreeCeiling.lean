import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleThreeRequests
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_three_ceiling

Topic: fair_division   Node: eb386c2b0739

Provenance: original. Related work: OP-4146, proposed here. Compare arXiv:2612.31277, Lemma 3.1 and Appendix A, on success relative to the AnyPrice share.

For each real c, if half_bundle_lottery holds at rate c for the real request masses half_bundle_three_requests and values v(i,S) equal to the cardinality of S as a real number, then c ≤ 6/7.
-/

theorem half_bundle_three_ceiling {c : ℝ}
    (h : half_bundle_lottery (fun _ S => (S.card : ℝ)) half_bundle_three_requests c) :
    c ≤ 6/7 := by
  obtain ⟨Ω, inst, q, B, A, hq, _, hj, hp⟩ := h
  let paid (i : Fin 3) (S : Finset (Fin 3)) (ω : Ω) :=
    if B ω i = S ∧ (S.card : ℝ) ≤ 2 * ((A ω i).card : ℝ) then q ω else 0
  let hits (i : Fin 3) (ω : Ω) := ∑ j : Fin 3, paid i {j} ω
  have one (i : Fin 3) (hi : i ≠ 2) : c ≤ ∑ ω, hits i ω := by
    unfold hits
    rw [Finset.sum_comm]
    have ht : (∑ _j : Fin 3, c * (1/3)) = c := by simp; ring
    rw [← ht]
    refine Finset.sum_le_sum fun j _ => ?_
    have hval : half_bundle_three_requests i {j} = 1/3 := by
      simp [half_bundle_three_requests, hi]
    rw [← hval]
    exact (hp i {j}).2
  have three : c * (1/3) ≤ ∑ ω, paid 2 Finset.univ ω := by
    have hv : half_bundle_three_requests 2 Finset.univ = 1/3 := by
      simp [half_bundle_three_requests, show (∅ : Finset (Fin 3)) ≠ Finset.univ by decide]
    rw [← hv]
    exact (hp 2 Finset.univ).2
  have cap : ∑ ω, (hits 0 ω + hits 1 ω + paid 2 Finset.univ ω) ≤ ∑ ω, 2 * q ω := by
    refine Finset.sum_le_sum fun ω _ => ?_
    have nn := hq.1 ω
    have bound (i : Fin 3) :
        hits i ω ≤ if 1 ≤ (A ω i).card then q ω else 0 := by
      by_cases hb : ∃ j, B ω i = {j}
      · obtain ⟨j, hj'⟩ := hb
        unfold hits
        rw [Finset.sum_eq_single j]
        · simp only [paid, hj', true_and, Finset.card_singleton, Nat.cast_one]
          split_ifs <;> first | linarith | (exfalso; norm_cast at *; omega)
        · intro l _ hlj
          simp [paid, hj', Ne.symm hlj]
        · simp
      · push Not at hb
        simp [hits, paid, hb]
        split <;> first | assumption | exact le_rfl
    have sizes : (A ω 0).card + (A ω 1).card + (A ω 2).card ≤ 3 := by
      rw [← Finset.card_union_of_disjoint (hj ω 0 1 (by decide)),
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨hj ω 0 2 (by decide), hj ω 1 2 (by decide)⟩)]
      simpa using Finset.card_le_univ (A ω 0 ∪ A ω 1 ∪ A ω 2)
    apply le_trans (add_le_add (add_le_add (bound 0) (bound 1)) (le_refl (paid 2 Finset.univ ω)))
    simp only [paid, Finset.card_univ, Fintype.card_fin]
    split_ifs <;> first | linarith | (exfalso; norm_cast at *; omega)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hq.2] at cap
  linarith [one 0 (by decide), one 1 (by decide)]
