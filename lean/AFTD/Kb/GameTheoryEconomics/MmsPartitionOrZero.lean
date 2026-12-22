import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# mms_partition_or_zero

Topic: fair_division   Node: a3001fe635c9

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

If a partition into n nonempty classes exists, one such partition attains the maximin share. Otherwise the share is at most zero.
-/

theorem mms_partition_or_zero {m n : ℕ} (hn : 0 < n) {v : Finset (Fin m) → ℝ}
    (h0 : v ∅ = 0) (hv : is_monotone_valuation v) :
    ((∃ P : Fin m → Fin n, ∀ j, (bundle_of P j).Nonempty) →
      ∃ P : Fin m → Fin n, ∀ j, (bundle_of P j).Nonempty ∧ maximin_share v n ≤ v (bundle_of P j)) ∧
    ((¬ ∃ P : Fin m → Fin n, ∀ j, (bundle_of P j).Nonempty) → maximin_share v n ≤ 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin m → Fin n) := ⟨fun _ => ⟨0, hn⟩⟩
  obtain ⟨P,hP⟩ := exists_eq_ciSup_of_finite
    (f := fun Q : Fin m → Fin n => ⨅ j, v (bundle_of Q j))
  have hp (j) : maximin_share v n ≤ v (bundle_of P j) := by
    unfold maximin_share
    rw [← hP]
    exact ciInf_le (Finite.bddBelow_range _) j
  by_cases he : ∀ j, (bundle_of P j).Nonempty
  · exact ⟨fun _ => ⟨P, fun j => ⟨he j, hp j⟩⟩, fun h => (h ⟨P,he⟩).elim⟩
  obtain ⟨j,hj⟩ := not_forall.mp he
  have hz : maximin_share v n ≤ 0 := by
    have e := hp j
    rw [Finset.not_nonempty_iff_eq_empty.mp hj, h0] at e
    exact e
  exact ⟨fun ⟨Q,hQ⟩ => ⟨Q, fun k => ⟨hQ k, hz.trans (hv.1.trans
    (hv.2 _ _ (Finset.empty_subset _)))⟩⟩, fun _ => hz⟩
