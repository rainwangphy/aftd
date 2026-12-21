import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsUpperRecutSystem
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EpmmsFirstFailingExtension
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# epmms_peak_from_tight_lower_block

Topic: fair_division   Node: 8917886cfaa1

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

In a family admitting redivision with no Hall solution, let a lower segment be matchable, and let it contain a nonempty tight block. Then there is a peak of a family member whose voters include both the divider and all voters of the tight block.
-/

open E3130 Finset

theorem epmms_peak_from_tight_lower_block {I B : Type} [DecidableEq I] [DecidableEq B]
    {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)} {P F R : Finset B}
    (g : recuts d v C) (p : P ∈ C) (i : I)
    (fp : F ⊆ P) (hf : halls d F) (lo : lowerBlock (v i) P F)
    (rf : R ⊆ F) (rt : tightBlock d R) :
    ∃ Q ∈ C, ∃ V, peak d Q V ∧ insert i (nb d R) ⊆ nb d V := by
  classical
  obtain ⟨Q, hQ, hFQ, haccept⟩ := g.cut P p i F fp (by
    intro a ha b hb hbn _
    exact lo a ha b hb hbn)
  have hfailsQ : ¬ halls d Q := g.fails Q hQ
  have hnot : ∃ X, X ⊆ Q ∧ #(nb d X) < #X := by
    simpa [halls] using hfailsQ
  obtain ⟨X, hXQ, hXgt⟩ := hnot
  have hXpos : 0 < gap d X := by
    unfold gap
    exact sub_pos.mpr (Int.ofNat_lt.mpr hXgt)
  obtain ⟨T, hTpow, hTmax⟩ := Finset.exists_max_image Q.powerset (gap d)
    ⟨Q, Finset.mem_powerset.mpr (subset_refl Q)⟩
  have hTQ : T ⊆ Q := Finset.mem_powerset.mp hTpow
  have hTpeak : peak d Q T := ⟨hTQ, fun U hU => hTmax U (Finset.mem_powerset.mpr hU)⟩
  have hTpos : 0 < gap d T := lt_of_lt_of_le hXpos (hTpeak.2 X hXQ)
  let A := Q.powerset.filter (fun U => peak d Q U)
  have hAne : A.Nonempty := ⟨T, Finset.mem_filter.mpr ⟨hTpow, hTpeak⟩⟩
  obtain ⟨V, hVA, hVmaxCard⟩ := Finset.exists_max_image A Finset.card hAne
  have hVA' := Finset.mem_filter.mp hVA
  have hVQ : V ⊆ Q := Finset.mem_powerset.mp hVA'.1
  have hVpeak : peak d Q V := hVA'.2
  have hVpos : 0 < gap d V := lt_of_lt_of_le hTpos (hVpeak.2 T hTQ)
  have hRQ : R ⊆ Q := rf.trans hFQ
  have hUnionQ : V ∪ R ⊆ Q := Finset.union_subset hVQ hRQ
  have hUnionLe : gap d (V ∪ R) ≤ gap d V := hVpeak.2 (V ∪ R) hUnionQ
  have hInterGapNonpos : gap d (V ∩ R) ≤ 0 := by
    have hsubF : V ∩ R ⊆ F := Finset.inter_subset_right.trans rf
    have hcard := hf (V ∩ R) hsubF
    unfold gap
    exact sub_nonpos.mpr (Int.ofNat_le.mpr hcard)
  have hRgap0 : gap d R = 0 := rt.2.2
  have hsg := supergap d V R
  have hUnionGe : gap d V ≤ gap d (V ∪ R) := by
    omega
  have hUnionEqGap : gap d (V ∪ R) = gap d V := le_antisymm hUnionLe hUnionGe
  have hUnionPeak : peak d Q (V ∪ R) := by
    refine ⟨hUnionQ, ?_⟩
    intro U hUQ
    rw [hUnionEqGap]
    exact hVpeak.2 U hUQ
  have hUnionMemA : V ∪ R ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUnionQ, hUnionPeak⟩
  have hUnionCardLe : #(V ∪ R) ≤ #V := hVmaxCard (V ∪ R) hUnionMemA
  have hVUnionEq : V = V ∪ R :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left hUnionCardLe
  have hUnionEqV : V ∪ R = V := hVUnionEq.symm
  have hRV : R ⊆ V := by
    intro x hx
    rw [← hUnionEqV]
    exact Finset.mem_union.mpr (Or.inr hx)
  have hNbSub : nb d R ⊆ nb d V := by
    intro x hx
    rw [nb] at hx ⊢
    rcases Finset.mem_biUnion.mp hx with ⟨b, hb, hxb⟩
    exact Finset.mem_biUnion.mpr ⟨b, hRV hb, hxb⟩
  have hnotVF : ¬ V ⊆ F := by
    intro hVF
    have hcard : #V ≤ #(nb d V) := hf V hVF
    have hnonpos : gap d V ≤ 0 := by
      unfold gap
      exact sub_nonpos.mpr (Int.ofNat_le.mpr hcard)
    omega
  have hex : ∃ b, b ∈ V ∧ b ∉ F := by
    by_contra h
    push Not at h
    exact hnotVF h
  obtain ⟨b, hbV, hbF⟩ := hex
  have hbQ : b ∈ Q := hVQ hbV
  have hib : i ∈ d b := haccept b hbQ hbF
  have hiV : i ∈ nb d V := by
    rw [nb]
    exact Finset.mem_biUnion.mpr ⟨b, hbV, hib⟩
  refine ⟨Q, hQ, V, hVpeak, ?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hiV
  · exact hNbSub hx
