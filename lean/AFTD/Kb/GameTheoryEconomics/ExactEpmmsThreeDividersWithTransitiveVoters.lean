import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeDividersInPeak
import AFTD.Kb.GameTheoryEconomics.ExactEpmmsTwoDividersWithTransitiveVoters
import AFTD.Kb.GameTheoryEconomics.EpmmsPeakForcesHighFailure
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsObstructingTriple
import AFTD.Kb.GameTheoryEconomics.EpmmsUpperRecutSystem
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes
import AFTD.Kb.GameTheoryEconomics.EpmmsCandidateRedivide
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoDividersInPeak
import AFTD.Kb.GameTheoryEconomics.IsAlphaEpmmsGoods

/-!
# exact_epmms_three_dividers_with_transitive_voters

Topic: fair_division   Node: fe4c59a8dc26

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

Choose three voters and one exceptional voter. If every nonexceptional voter either accepts every bundle accepted by one of the chosen three or exhibits no failure of transitivity on a disjoint triple with both lower bundles rejected, there is an exact EPMMS allocation. There is no restriction on the number of agents, the number of goods or the orderings.
-/

set_option maxHeartbeats 2000000
open E3130 Finset

theorem exact_epmms_three_dividers_with_transitive_voters {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (i j l r : Fin n)
    (h : ∀ k, k = r ∨ covers u k i ∨ covers u k j ∨ covers u k l ∨ transitiveRejections u k) :
    ∃ σ : Fin m → Fin n, is_alpha_epmms_goods 1 u σ := by
  classical
  by_contra bad
  have g := epmms_upper_recut_system u hu bad i
  obtain ⟨P,T,K,hp,s⟩ := epmms_extremal_hall_obstruction (votes u) (pool u) {i,j,l}
    (epmms_three_dividers_in_peak g i j l) (nohall bad)
  have hc : 2 ≤ (univ \ nb (votes u) T).card := by
    obtain ⟨⟨x,hx,ex⟩,_⟩ := member_pool.mp hp.1
    have cp : P.card = n := by
      rw [← ex,card_image_of_injective _ (tag_inj _),card_univ,Fintype.card_fin]
    have full : nb (votes u) P = univ := by
      apply eq_univ_of_forall
      intro k
      obtain ⟨a,ha,_⟩ := fav u hu x hx k
      rw [← ex]
      exact incl (mem_image_of_mem (tag x) (mem_univ a)) (voter.mpr ha)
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
  have obs := epmms_peak_forces_high_failure u hu hp
  have sub : univ \ nb (votes u) T ⊆ {r} := by
    intro k hk
    have nk := (mem_sdiff.mp hk).2
    rcases h k with e|c|c|c|tr
    · exact mem_singleton.mpr e
    · exact (nk (cover_nb c (s (by simp)))).elim
    · exact (nk (cover_nb c (s (by simp)))).elim
    · exact (nk (cover_nb c (s (by simp)))).elim
    obtain ⟨A,B,C,_,_,rA,rB,b⟩ := obs k nk
    exact (tr A B.2 C rA rB b).elim
  have le := card_le_card sub
  rw [card_singleton] at le
  omega
