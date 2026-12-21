import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoDividersInPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes
import AFTD.Kb.GameTheoryEconomics.EpmmsObstructingTriple
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsPeakForcesHighFailure
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsCandidateRedivide

/-!
# epmms_simultaneous_high_obstructions

Topic: fair_division   Node: b1cad2ad76f8

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

If an exact allocation fails to exist, any two designated voters belong to the neighborhood of an extremal peak, and at least two distinct voters are outside. Every outside voter rejects all peak bundles, yet has a nontransitive failure through a bundle of this peak above all bundles in its least peak. This holds for arbitrary rankings and sizes, with repeated empty bundles treated as separate slots.
-/

set_option maxHeartbeats 2000000
open E3130 Finset

theorem epmms_simultaneous_high_obstructions {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (bad : ¬ Sol u) (i j : Fin n) :
    ∃ P T K, crown (votes u) (pool u) P T K ∧ {i,j} ⊆ nb (votes u) T ∧
      2 ≤ (univ \ nb (votes u) T).card ∧
      ∀ k, k ∉ nb (votes u) T →
        ∃ A B C, B ∈ T \ K ∧ (∀ z ∈ K, worth (u k) z.2 ≤ worth (u k) A) ∧
          ¬ takes u k A ∧ ¬ takes u k B.2 ∧ barrier (u k) A B.2 C := by
  classical
  obtain ⟨P,T,K,h,s⟩ := epmms_extremal_hall_obstruction (votes u) (pool u) {i,j}
    (epmms_two_dividers_in_peak u hu bad i j) (nohall bad)
  refine ⟨P,T,K,h,s,?_,epmms_peak_forces_high_failure u hu h⟩
  obtain ⟨⟨x,hx,ex⟩,_⟩ := member_pool.mp h.1
  have cp : P.card = n := by
    rw [← ex,card_image_of_injective _ (tag_inj _),card_univ,Fintype.card_fin]
  have full : nb (votes u) P = univ := by
    apply eq_univ_of_forall
    intro k
    obtain ⟨a,ha,_⟩ := fav u hu x hx k
    rw [← ex]
    exact incl (mem_image_of_mem (tag x) (mem_univ a)) (voter.mpr ha)
  have lt := h.2.2.1
  unfold gap at lt
  have tp := h.2.1.1
  have lt' : T.card < P.card := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨tp,?_⟩
    intro e
    rw [e,full,card_univ,Fintype.card_fin] at lt
    omega
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega
