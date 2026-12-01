import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfFourConsecutiveContacts
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfThreeContactsWithAntipodes
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation

/-!
# pk_free_six_loss_neighbor_missing_consecutive_sites_is_pure

Topic: graphs   Node: 6af965172cd7

Provenance: helper lemma. Local six-cycle exit geometry under the original loss condition in OP-606.

Under the original singleton loss hypothesis, any robber neighbor missing two consecutive sites 0 and 1 of the marked six-cycle has exactly the antipodal pair 2 and 5 as its cycle neighborhood.
-/

theorem pk_free_six_loss_neighbor_missing_consecutive_sites_is_pure {V : Type*} (G : SimpleGraph V) (hc : G.Connected) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G) (r w : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i)) (lose : ¬CopsCanWinFrom G 3 (Op606Rotation.block f) r) (rw : G.Adj r w) (n0 : ¬G.Adj w (f 0)) (n1 : ¬G.Adj w (f 1)) : Op606Force.sign f w 36 := by
  classical
  have h2 : G.Adj w (f 2) := by
    by_contra n2
    by_cases h3 : G.Adj w (f 3)
    ·
      exact Op606Pure.path6 G hp (f 0) (f 1) (f 2) (f 3) w r
        (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1))
        (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 1 2))
        (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 2 3))
        h3.symm
        rw.symm
        (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp h))
        (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp h))
        (fun h => n0 h.symm)
        (fun h => (far 0).2 h.symm)
        (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp h))
        (fun h => n1 h.symm)
        (fun h => (far 1).2 h.symm)
        (fun h => n2 h.symm)
        (fun h => (far 2).2 h.symm)
        (fun h => (far 3).2 h.symm)
    · by_cases h4 : G.Adj w (f 4)
      ·
        exact Op606Pure.path6 G hp (f 0) (f 1) (f 2) (f 3) (f 4) w
          (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1))
          (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 1 2))
          (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 2 3))
          (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 3 4))
          h4.symm
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp h))
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp h))
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 4) (f.map_rel_iff.mp h))
          (fun h => n0 h.symm)
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp h))
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 4) (f.map_rel_iff.mp h))
          (fun h => n1 h.symm)
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 4) (f.map_rel_iff.mp h))
          (fun h => n2 h.symm)
          (fun h => h3 h.symm)
      · have h5 : G.Adj w (f 5) := by
          obtain ⟨i,hi⟩ := single w rw
          fin_cases i <;> first | contradiction | exact hi
        exact Op606Pure.path6 G hp (f 1) (f 2) (f 3) (f 4) (f 5) w
          (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 1 2))
          (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 2 3))
          (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 3 4))
          (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 4 5))
          h5.symm
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp h))
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 4) (f.map_rel_iff.mp h))
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 5) (f.map_rel_iff.mp h))
          (fun h => n1 h.symm)
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 4) (f.map_rel_iff.mp h))
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 5) (f.map_rel_iff.mp h))
          (fun h => n2 h.symm)
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp h))
          (fun h => h3 h.symm)
          (fun h => h4 h.symm)
  have h5 : G.Adj w (f 5) := by
    by_contra n5
    by_cases h4 : G.Adj w (f 4)
    ·
      exact Op606Pure.path6 G hp (f 1) (f 0) (f 5) (f 4) w r
        (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 1 0))
        (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 5))
        (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 5 4))
        h4.symm
        rw.symm
        (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 5) (f.map_rel_iff.mp h))
        (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 4) (f.map_rel_iff.mp h))
        (fun h => n1 h.symm)
        (fun h => (far 1).2 h.symm)
        (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 4) (f.map_rel_iff.mp h))
        (fun h => n0 h.symm)
        (fun h => (far 0).2 h.symm)
        (fun h => n5 h.symm)
        (fun h => (far 5).2 h.symm)
        (fun h => (far 4).2 h.symm)
    · by_cases h3 : G.Adj w (f 3)
      ·
        exact Op606Pure.path6 G hp (f 0) (f 5) (f 4) (f 3) w r
          (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 5))
          (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 5 4))
          (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 4 3))
          h3.symm
          rw.symm
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 4) (f.map_rel_iff.mp h))
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp h))
          (fun h => n0 h.symm)
          (fun h => (far 0).2 h.symm)
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 5 3) (f.map_rel_iff.mp h))
          (fun h => n5 h.symm)
          (fun h => (far 5).2 h.symm)
          (fun h => h4 h.symm)
          (fun h => (far 4).2 h.symm)
          (fun h => (far 3).2 h.symm)
      ·
        exact Op606Pure.path6 G hp (f 0) (f 5) (f 4) (f 3) (f 2) w
          (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 5))
          (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 5 4))
          (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 4 3))
          (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 3 2))
          h2.symm
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 4) (f.map_rel_iff.mp h))
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp h))
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp h))
          (fun h => n0 h.symm)
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 5 3) (f.map_rel_iff.mp h))
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 5 2) (f.map_rel_iff.mp h))
          (fun h => n5 h.symm)
          (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 4 2) (f.map_rel_iff.mp h))
          (fun h => h4 h.symm)
          (fun h => h3 h.symm)
  have extra : ¬G.Adj w (f 3) ∧ ¬G.Adj w (f 4) := by
    by_cases h3 : G.Adj w (f 3)
    · by_cases h4 : G.Adj w (f 4)
      · have sig : Op606Force.sign (Op606Rotation.turn f 2) w 15 := by
          intro i
          fin_cases i
          · exact iff_of_true h2 (by decide)
          · exact iff_of_true h3 (by decide)
          · exact iff_of_true h4 (by decide)
          · exact iff_of_true h5 (by decide)
          · exact iff_of_false n0 (by decide)
          · exact iff_of_false n1 (by decide)
        exact False.elim (lose (pk_free_six_hole_singleton_deep_robber_of_four_consecutive_contacts G hc hp f r far single w rw 2 sig))
      · have sig : ∀ i : Fin 6, G.Adj w (f i) ↔ i=2 ∨ i=3+2 ∨ i=3 := by
          intro i
          fin_cases i <;> simp_all
        exact False.elim (lose (pk_free_six_hole_singleton_deep_robber_of_three_contacts_with_antipodes G hc hp f r far single w rw 2 3 (by decide) (by decide) sig))
    · by_cases h4 : G.Adj w (f 4)
      · have sig : ∀ i : Fin 6, G.Adj w (f i) ↔ i=2 ∨ i=3+2 ∨ i=4 := by
          intro i
          fin_cases i <;> simp_all
        exact False.elim (lose (pk_free_six_hole_singleton_deep_robber_of_three_contacts_with_antipodes G hc hp f r far single w rw 2 4 (by decide) (by decide) sig))
      · exact ⟨h3,h4⟩
  rcases extra with ⟨n3,n4⟩
  intro i
  fin_cases i
  · exact iff_of_false n0 (by decide)
  · exact iff_of_false n1 (by decide)
  · exact iff_of_true h2 (by decide)
  · exact iff_of_false n3 (by decide)
  · exact iff_of_false n4 (by decide)
  · exact iff_of_true h5 (by decide)
