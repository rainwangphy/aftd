import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoBox
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints

/-!
# condorcet_clock_shared_monotone

Topic: social_choice   Node: 8ddc795cd40c

Provenance: helper lemma. OP-4157, IN-2737. Joint private and shared price test for condorcet_clock_private_drift and condorcet_clock_shared_echo_price. See state/campaigns/condorcet_four_tools/clock_transfer.md.

The shared terminal contribution for fixed private survivals increases when the three inactive masses increase within their permitted ranges.
-/

theorem condorcet_clock_shared_monotone (w x y z a b c d e f : ℝ)
    (wl : 0 ≤ w) (wh : w ≤ 21/50)
    (al : 0 ≤ a) (bl : 0 ≤ b) (cl : 0 ≤ c)
    (ad : a ≤ d) (be : b ≤ e) (cf : c ≤ f)
    (dx : d ≤ x) (ey : e ≤ y) (fz : f ≤ z) :
    let price := fun i j k =>
      (ClockEcho.transfer w - 2*ClockEcho.K w)*(x*y*z-i*j*k) -
      (ClockEcho.K w+28/25)*i*j*k+56/25*ClockEcho.joint x y z i j k
    price a b c ≤ price d e f := by
  intro price
  have ht := (ClockEcho.gains w wl wh).2.1
  have dp := al.trans ad
  have ep := bl.trans be
  have fp := cl.trans cf
  have m := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr
    (show a*b*c ≤ d*e*f by gcongr))
  obtain ⟨l,lp,rfl⟩ := exists_nonneg_add_of_le ad
  obtain ⟨m',mp,rfl⟩ := exists_nonneg_add_of_le be
  obtain ⟨n,np,rfl⟩ := exists_nonneg_add_of_le cf
  obtain ⟨u,up,rfl⟩ := exists_nonneg_add_of_le dx
  obtain ⟨v,vp,rfl⟩ := exists_nonneg_add_of_le ey
  obtain ⟨t,tp,rfl⟩ := exists_nonneg_add_of_le fz
  apply sub_nonneg.mp
  apply le_trans m
  unfold price ClockEcho.joint ClockEcho.cross
  apply sub_nonneg.mp
  ring_nf
  positivity
