import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsQuotaLabelReserve
import AFTD.Kb.GameTheoryEconomics.MmsPartitionOrZero
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# subadditive_mms_quota_priority

Topic: fair_division   Node: 7802003c4870

Provenance: helper lemma. OP-4106, session 6 of subadditive_half_mms. See state/campaigns/subadditive_half_mms/reserve.md. Compare arXiv:2612.31277 §4 on the open problem and arXiv:2502.05141 §4.1 on three-agent mixed benchmarks. Application of mms_quota_label_reserve to a priority agent and k restricted valuations.

Let k be positive. For k+1 agents on m goods let all valuations be normalized, monotone and subadditive. Each agent other than agent zero has k pairwise disjoint classes, each with a positive integer quota r, size at least 2r−1, and every r-element subset of the class is worth at least half of that agent's k-way maximin share. Quotas may vary by class. Then a complete allocation gives agent zero its full (k+1)-way maximin share and every other agent at least half their k-way maximin share.
-/

theorem subadditive_mms_quota_priority (k m : ℕ) (hk : 0 < k)
    (v : Fin (k+1) → Finset (Fin m) → ℝ)
    (C : Fin k → Fin k → Finset (Fin m)) (r : Fin k → Fin k → ℕ) :
    (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) →
    (∀ i, Pairwise fun j l => Disjoint (C i j) (C i l)) →
    (∀ i j, 0 < r i j ∧ 2 * r i j ≤ (C i j).card + 1 ∧
      ∀ X ⊆ C i j, X.card = r i j → (1/2 : ℝ) * maximin_share (v i.succ) k ≤ v i.succ X) →
    ∃ σ : Fin m → Fin (k+1), maximin_share (v 0) (k+1) ≤ v 0 (bundle_of σ 0) ∧
      ∀ i : Fin k, (1/2 : ℝ) * maximin_share (v i.succ) k ≤ v i.succ (bundle_of σ i.succ) := by
  intro hv hC hr
  have : Nonempty (Fin (k + 1)) := ⟨0⟩
  have : Nonempty (Fin m → Fin (k + 1)) := ⟨fun _ => 0⟩
  obtain ⟨P, hP⟩ := exists_eq_ciSup_of_finite
    (f := fun Q : Fin m → Fin (k + 1) => ⨅ j, v 0 (bundle_of Q j))
  have hp (j : Fin (k + 1)) : maximin_share (v 0) (k + 1) ≤ v 0 (bundle_of P j) := by
    unfold maximin_share
    rw [← hP]
    exact ciInf_le (Finite.bddBelow_range _) j
  have h_disj_P : Pairwise fun j l => Disjoint (bundle_of P j) (bundle_of P l) := by
    intro j l hjl
    rw [Finset.disjoint_left]
    intro x hx hl
    rw [bundle_of, Finset.mem_filter] at hx hl
    exact hjl (hx.2.symm.trans hl.2)
  have h_nonempty_k : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨p, hp_res⟩ := mms_quota_label_reserve C r (by rfl)
    (fun i j => (hr i j).1) (fun i j => (hr i j).2.1) hC
  rw [Fintype.card_fin] at hp_res
  obtain ⟨j, A, hA_prop, hA_disj⟩ := hp_res (bundle_of P) h_disj_P
  let σ : Fin m → Fin (k + 1) := fun x =>
    if h : ∃ i : Fin k, x ∈ A i then (Classical.choose h).succ else 0
  use σ
  constructor
  · have h_Dj_sub : bundle_of P j ⊆ bundle_of σ 0 := by
      intro x hx
      rw [bundle_of, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp [σ]
      have h_not : ¬ ∃ i : Fin k, x ∈ A i := by
        rintro ⟨i, hi⟩
        exact Finset.disjoint_left.mp (hA_prop i).2.2 hi hx
      rw [dif_neg h_not]
    have h_mono_0 := (hv 0).2.1
    exact (hp j).trans (h_mono_0.2 _ _ h_Dj_sub)
  · intro i
    have h_Ai_sub : A i ⊆ bundle_of σ i.succ := by
      intro x hx
      rw [bundle_of, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp [σ]
      have h : ∃ i' : Fin k, x ∈ A i' := ⟨i, hx⟩
      rw [dif_pos h]
      have h_eq : Classical.choose h = i := by
        by_contra hc
        have hd := hA_disj hc
        exact Finset.disjoint_left.mp hd (Classical.choose_spec h) hx
      rw [h_eq]
    have h_mono_i := (hv i.succ).2.1
    have h_share := (hr i (p i)).2.2 (A i) (hA_prop i).1 (hA_prop i).2.1
    exact h_share.trans (h_mono_i.2 _ _ h_Ai_sub)
