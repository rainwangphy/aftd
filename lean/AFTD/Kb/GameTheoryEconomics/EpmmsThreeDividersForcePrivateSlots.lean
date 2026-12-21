import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeDividersInPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsUpperRecutSystem
import AFTD.Kb.GameTheoryEconomics.EpmmsPeakForcesHighFailure
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoDividersInPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsCandidateRedivide

/-!
# epmms_three_dividers_force_private_slots

Topic: fair_division   Node: 9461fdd620d0

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

If exact EPMMS fails, then for every three selected voters there is a supported partition with a peak whose neighborhood includes the three and misses at least two other voters. In particular the peak has at least four slots all rejected by those two other voters.
-/

open E3130 Finset

theorem epmms_three_dividers_force_private_slots {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (bad : ¬ Sol u)
    (S : Finset (Fin n)) (hs : S.card = 3) :
    ∃ P ∈ pool u, ∃ T, peak (votes u) P T ∧ S ⊆ nb (votes u) T ∧
      4 ≤ T.card ∧ 2 ≤ (univ \ nb (votes u) T).card := by
  classical
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := card_eq_three.mp hs
  have g := epmms_upper_recut_system u hu bad i
  obtain ⟨P, T, K, hp, s⟩ := epmms_extremal_hall_obstruction (votes u) (pool u) {i, j, k}
    (epmms_three_dividers_in_peak g i j k) (nohall bad)
  refine ⟨P, hp.1, T, hp.2.1, s, ?_, ?_⟩
  · have lt := hp.2.2.1
    unfold gap at lt
    have le : 3 ≤ (nb (votes u) T).card := by
      have cs : ({i, j, k} : Finset (Fin n)).card = 3 := card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩
      rw [← cs]
      exact card_le_card s
    omega
  · obtain ⟨⟨x,hx,ex⟩,_⟩ := member_pool.mp hp.1
    have cp : P.card = n := by
      rw [← ex,card_image_of_injective _ (tag_inj _),card_univ,Fintype.card_fin]
    have full : nb (votes u) P = univ := by
      apply eq_univ_of_forall
      intro a
      obtain ⟨b,ha,_⟩ := fav u hu x hx a
      rw [← ex]
      exact incl (mem_image_of_mem (tag x) (mem_univ b)) (voter.mpr ha)
    have lt := hp.2.2.1
    unfold gap at lt
    have tp := hp.2.1.1
    have lt' : T.card < P.card := by
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨tp,?_⟩
      intro e
      rw [e,full,card_univ,Fintype.card_fin] at lt
      omega
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
