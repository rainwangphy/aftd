import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoSplitPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitUpgradePivot
import AFTD.Kb.GameTheoryEconomics.EpmmsMissingTurnOrdered
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoVoterCrossComparison

/-!
# epmms_paired_turn_agreement

Topic: fair_division   Node: f3bfaece608e

Provenance: helper lemma. OP-3130, IN-2742. Step in the paired turn route in state/campaigns/exact_epmms_all_additive_goods.md. AFTD experiments 79306–79456. Compare arXiv:2612.06515 Section 6 on pairwise acceptance and arXiv:2612.28336 on the four-agent case.

For every drawing by the first voter one original B is accepted by both and has the following property. Cut the other original with Y into S,T. Suppose the first prices T at most at X and the second prices S at most at X. Then the first rejects S and S has two distinct positive price splits, or the second rejects T and T has two distinct positive price splits. In particular opposite choices on two short pieces are impossible.
-/

set_option maxHeartbeats 2500000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering E3130.Joint
namespace E3130.Joint
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
  {A B X Y : Goods m}

def agreeShort (u : Fin 4 → Fin m → ℝ) (a b : Fin 4) (X B : Goods m) :=
  ∀ S T, four B X S T → worth (u a) T ≤ worth (u a) X →
    worth (u b) S ≤ worth (u b) X →
    (¬ takes u a S ∧ twoPrices (u a) S ∧ 2 < S.card) ∨
      (¬ takes u b T ∧ twoPrices (u b) T ∧ 2 < T.card)

lemma twoWay (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i) (r : Test u a b X Y)
    (yx : worth (u b) Y ≤ worth (u b) X) (p : four A B X Y)
    (aa : takes u a A) (ab : takes u a B) (bb : takes u b B) :
    agreeShort u a b X B := by
  intro S T f tx sx
  by_cases sa : takes u a S
  · have tb : ¬ takes u b T := fun w =>
      bothFixed r.mx.2.2 ab bb ⟨S,T,f.bc.ab.cd.bc,sa,w⟩
    exact .inr ⟨tb,epmms_two_split_prices u hu b B X T S f.cd r.bx
      (r.cb B A p.ab bb aa).1 sx tb⟩
  exact .inl ⟨sa,epmms_two_split_prices u hu a B X S T f r.ax
    (r.noDrawX hu e yx (A:=B) (B:=A) ⟨p.ab,ab,aa⟩) tx sa⟩
end E3130.Joint

theorem epmms_paired_turn_agreement {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (A B X Y : Goods m) (r : E3130.Joint.Test u a b X Y)
    (yx : worth (u b) Y ≤ worth (u b) X) (d : drawn u a X Y A B) :
    (takes u b B ∧ agreeShort u a b X B) ∨ (takes u b A ∧ agreeShort u a b X A) := by
  obtain ⟨p,aa,ab⟩ := d
  rcases choose4 hu e b p r.bx r.byy with ba|bb
  · exact .inr ⟨ba,twoWay hu e r yx p.ab ab aa ba⟩
  exact .inl ⟨bb,twoWay hu e r yx p aa ab bb⟩
