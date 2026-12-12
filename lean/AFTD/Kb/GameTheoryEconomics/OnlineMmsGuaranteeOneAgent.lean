import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# online_mms_guarantee_one_agent

Topic: fair_division   Node: 5fa663167361

Provenance: helper lemma. arXiv:2611.31732, Sec. 2

For any number of valuation types k, any number of items m, and any profile of k nonnegative additive valuations v : Fin k → Fin m → ℝ, there exists a deterministic online allocation policy alloc : (Fin 1 → Fin k) → (Fin m → Fin 1) (satisfying that for each arrival j, the bundle allocated to j depends only on the arrival types up to j) guaranteeing the single arriving agent at least 1 times her 1-agent maximin share under valuation v(t_j) on every arrival sequence t : Fin 1 → Fin k.
-/

lemma online_mms_guarantee_one_agent_bundle_of_fin_one {m : ℕ} (P : Fin m → Fin 1) (j : Fin 1) :
    bundle_of P j = Finset.univ := by
  unfold bundle_of
  ext x
  simp [Subsingleton.elim (P x) j]

lemma online_mms_guarantee_one_agent_maximin_share_one {m : ℕ} (v : Finset (Fin m) → ℝ) :
    maximin_share v 1 = v Finset.univ := by
  unfold maximin_share
  rw [ciSup_unique, ciInf_unique, online_mms_guarantee_one_agent_bundle_of_fin_one]

/-- For any number of types k and a single agent, the online policy allocating all goods guarantees 1 times her maximin share. -/
theorem online_mms_guarantee_one_agent (k : ℕ) :
    ∀ (m : ℕ) (v : Fin k → Fin m → ℝ) (hv : ∀ i g, 0 ≤ v i g),
      ∃ alloc : (Fin 1 → Fin k) → (Fin m → Fin 1),
        (∀ (j : Fin 1) (t t' : Fin 1 → Fin k),
          (∀ i : Fin 1, i ≤ j → t i = t' i) →
          bundle_of (alloc t) j = bundle_of (alloc t') j) ∧
        ∀ (t : Fin 1 → Fin k) (j : Fin 1),
          (1 : ℝ) * maximin_share (additive_valuation (v (t j))) 1 ≤
            additive_valuation (v (t j)) (bundle_of (alloc t) j) := by
  intro m v _
  use fun _ => default
  refine ⟨fun _ _ _ _ => rfl, fun t j => ?_⟩
  rw [one_mul, online_mms_guarantee_one_agent_maximin_share_one, online_mms_guarantee_one_agent_bundle_of_fin_one]
