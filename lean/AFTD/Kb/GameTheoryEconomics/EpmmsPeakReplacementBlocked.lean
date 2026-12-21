import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# epmms_peak_replacement_blocked

Topic: fair_division   Node: 5c7bae82f03d

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

Choose a maximum-deficiency set T across candidate families, whose neighborhood is inclusion-maximal among peak neighborhoods, and with minimum deficiency at that neighborhood. Let K be the least peak in the same family. If z is in K, every candidate family retaining T except for z must include either z itself or a new object supported entirely by the old neighbors of T.
-/

set_option maxHeartbeats 2000000
open E3130 Finset

theorem epmms_peak_replacement_blocked {I B : Type} [DecidableEq I] [DecidableEq B]
    {d : B → Finset I} {C : Finset (Finset B)} {P T K : Finset B}
    (h : crown d C P T K) (z : B) (hz : z ∈ K)
    (Q : Finset B) (hq : Q ∈ C) (keep : T.erase z ⊆ Q) :
    ∃ b ∈ Q, b ∉ P.erase z ∧ d b ⊆ nb d T := by
  obtain ⟨_,tp,_,_,_,least,mx,mn⟩ := h
  have zt := least T tp hz
  have drop (X) (hx : X ⊆ P.erase z) : gap d X < gap d T := by
    by_contra! he
    have xp : peak d P X := ⟨hx.trans (erase_subset _ _),fun Y hy => (tp.2 Y hy).trans he⟩
    exact (notMem_erase z P) (hx (least X xp hz))
  let R := T.erase z
  have rp : R ⊆ P.erase z := erase_subset_erase z tp.1
  have eq : nb d R = nb d T ∧ gap d R + 1 = gap d T := by
    have sub := E3130.mono d (show R ⊆ T from erase_subset _ _)
    have low := drop _ rp
    have le := card_le_card sub
    have e : R.card + 1 = T.card := card_erase_add_one zt
    unfold gap at low ⊢
    exact ⟨eq_of_subset_of_card_le sub (by omega),by omega⟩
  obtain ⟨U,up⟩ := has_peak d Q
  let V := R ∪ U
  have vp : peak d Q V := by
    refine ⟨union_subset keep up.1,?_⟩
    have l := drop (R ∩ U) (inter_subset_left.trans rp)
    have s := supergap d R U
    intro W hw
    have w := up.2 _ hw
    have g := eq.2
    unfold V
    omega
  have tv : nb d T ⊆ nb d V := by
    rw [← eq.1];exact E3130.mono d subset_union_left
  have ev := eq_of_subset_of_card_le tv (mx _ hq _ vp tv)
  have f := mn _ hq _ vp tv (congrArg Finset.card ev.symm)
  have ns : ¬ V ⊆ P.erase z := fun a => (drop _ a).not_ge f
  obtain ⟨b,hb,bn⟩ := not_subset.mp ns
  exact ⟨b,vp.1 hb,bn,(incl hb).trans (subset_of_eq ev.symm)⟩
