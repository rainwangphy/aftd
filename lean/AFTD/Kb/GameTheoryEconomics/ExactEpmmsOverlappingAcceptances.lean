import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsOverlappingDividersInPeak
import AFTD.Kb.GameTheoryEconomics.ExactEpmmsThreeDividersWithTransitiveVoters
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsUpperRecutSystem
import AFTD.Kb.GameTheoryEconomics.EpmmsPeakForcesHighFailure
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes
import AFTD.Kb.GameTheoryEconomics.ExactEpmmsTwoDividersWithTransitiveVoters
import AFTD.Kb.GameTheoryEconomics.EpmmsCandidateRedivide
import AFTD.Kb.GameTheoryEconomics.IsAlphaEpmmsGoods
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsObstructingTriple
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoDividersInPeak

/-!
# exact_epmms_overlapping_acceptances

Topic: fair_division   Node: 6d5d80b14728

Provenance: original. Related work: OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 3 and 4 on four agents and two types with an extra voter.

Let n and m be natural numbers, u the nonnegative real item values of n agents over m goods, S a finite set of agents and e,r two agents, not necessarily distinct or in S. Suppose for every bundle b accepted by a member of S other than e the set S minus voters u b has cardinality at most two. Assume that for every voter k, either k equals r or there exists i in S such that covers u k i (k accepts every bundle that i accepts), or transitiveRejections u k holds. Then some allocation satisfies is_alpha_epmms_goods 1 u.
-/

theorem exact_epmms_overlapping_acceptances {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (S : Finset (Fin n)) (e r : Fin n)
    (hov : ∀ b, (∃ a ∈ S, a ≠ e ∧ a ∈ E3130.voters u b) →
      (S \ E3130.voters u b).card ≤ 2)
    (h : ∀ k, k = r ∨ (∃ i ∈ S, E3130.covers u k i) ∨ E3130.transitiveRejections u k) :
    ∃ σ : Fin m → Fin n, is_alpha_epmms_goods 1 u σ := by
  open E3130 Finset in
  classical
  by_contra bad
  have g := epmms_upper_recut_system u hu bad r
  obtain ⟨P, T, K, hp, s⟩ := epmms_extremal_hall_obstruction (votes u) (pool u) S
    (epmms_overlapping_dividers_in_peak g S e (fun b => hov b.2)) (nohall bad)
  have hc : 2 ≤ (univ \ nb (votes u) T).card := by
    obtain ⟨⟨x, hx, ex⟩, _⟩ := member_pool.mp hp.1
    have cp : P.card = n := by
      rw [← ex, card_image_of_injective _ (tag_inj _), card_univ, Fintype.card_fin]
    have full : nb (votes u) P = univ := by
      apply eq_univ_of_forall
      intro k
      obtain ⟨a, ha, _⟩ := fav u hu x hx k
      rw [← ex]
      exact incl (mem_image_of_mem (tag x) (mem_univ a)) (voter.mpr ha)
    have lt := hp.2.2.1
    unfold gap at lt
    have tp := hp.2.1.1
    have lt' : T.card < P.card := by
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨tp, ?_⟩
      intro heq
      rw [heq, full, card_univ, Fintype.card_fin] at lt
      omega
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  have obs := epmms_peak_forces_high_failure u hu hp
  have sub : univ \ nb (votes u) T ⊆ {r} := by
    intro k hk
    have nk := (mem_sdiff.mp hk).2
    rcases h k with heq | ⟨i, hi, c⟩ | tr
    · exact mem_singleton.mpr heq
    · exact (nk (cover_nb c (s hi))).elim
    · obtain ⟨A, B, C, _, _, rA, rB, b⟩ := obs k nk
      exact (tr A B.2 C rA rB b).elim
  have le := card_le_card sub
  rw [card_singleton] at le
  omega
