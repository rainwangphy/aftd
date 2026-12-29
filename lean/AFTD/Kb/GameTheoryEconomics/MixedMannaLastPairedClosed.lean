import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaLastPairedBarrier
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepGap
import AFTD.Kb.GameTheoryEconomics.MixedMannaCenterSafe
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepTop
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowOfSelectingBuyer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowOfRemaining
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallItems
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallResidual
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowPayer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.MixedMannaPricePairBand
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare

/-!
# mixed_manna_last_paired_closed

Topic: fair_division   Node: 2c5eb1714060

Provenance: helper lemma. OP-13, IN-3265. Highest paired level argument extending the absence of reverse witnesses from an open upper interval to its endpoint when the target's third share meets the prescribed floor.

For three additive agents with common weak item signs and any corner floors let B be an efficient point meeting the first-step floors and satisfying both leaf comparisons, with maximal center utility t among such points. Suppose efficient points meeting the first floors with center utility strictly above t exist, and all fail i toward k in one fixed order of the leaves. Suppose one third of k's total meets its floor (strict at 0, weak at 1). If any assignment, efficient or otherwise, with center utility at least t has the reverse failure k toward i and gives k at least its weak floor, then there is an efficient paired point E at t satisfying all outgoing center comparisons. Its utility at i strictly exceeds that of every assignment in the first-step region with center utility strictly above t.
-/

open MannaWindow MannaBoundary MannaCycle MannaSplit MixedManna MannaCrest MannaThird Finset

theorem mixed_manna_last_paired_closed (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (A : Corners m) (hs : same v) (B : Assignment m) (b : paired v A B)
    (top : ∀ D, paired v A D → own v 2 D ≤ own v 2 B)
    (i k : Fin 3) (order : (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0))
    (rich : meets v A k ((∑ d, v k d)/3))
    (ne : ∃ D, efficient v D ∧ inside v A D ∧ own v 2 B < own v 2 D)
    (dir : ∀ D, efficient v D → inside v A D → own v 2 B < own v 2 D → fails v D i k)
    (rev : ∃ W, own v 2 B ≤ own v 2 W ∧
      (if k = 0 then own v 0 (A false false) else own v 1 (A true true)) ≤ own v k W ∧
      fails v W k i) :
    ∃ E, paired v A E ∧ own v 2 E = own v 2 B ∧ (∀ j, ¬ fails v E 2 j) ∧
      ∀ D, inside v A D → own v 2 B < own v 2 D → own v i D < own v i E := by
  let R := fun D => efficient v D ∧ inside v A D ∧ own v 2 B < own v 2 D
  obtain ⟨H,w,hi⟩ := chooseMax R (own v i) ne
  have cap (D) (d : inside v A D) (t : own v 2 B < own v 2 D) : own v i D ≤ own v i H := by
    obtain ⟨E,e,a⟩ := improve v D
    exact (a i).trans (hi E ⟨e,⟨d.1.trans_le (a 0),d.2.1.trans (a 1),d.2.2.trans (a 2)⟩,t.trans_le (a 2)⟩)
  have f := dir H w.1 w.2.1 w.2.2
  have ik : i ≠ k := by rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have k2 : k ≠ 2 := by rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have i2 : i ≠ 2 := by rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨W,wt,wk,wf⟩ := rev
  obtain ⟨L,⟨lt,lf⟩,left⟩ := chooseMax (fun D => own v 2 B ≤ own v 2 D ∧ fails v D i k)
    (own v i) ⟨H,w.2.2.le,f⟩
  obtain ⟨K,⟨kt,kf⟩,right⟩ := chooseMax (fun D => own v 2 B ≤ own v 2 D ∧ fails v D k i)
    (own v k) ⟨W,wt,wf⟩
  obtain ⟨C,ci,ck,c2⟩ := crossing v hs i k 2 ik k2 i2.symm L K lf kf
  obtain ⟨E,e,u⟩ := improve v C
  have ei := ci.trans_le (u i)
  have ek := ck.trans_le (u k)
  have et := (le_min lt kt).trans (c2.trans (u 2))
  have gain := (left H ⟨w.2.2.le,f⟩).trans_lt ei
  have floor := (wk.trans (right W ⟨wt,wf⟩)).trans_lt ek
  have a : ¬ fails v E i k := fun q => ei.not_ge (left E ⟨et,q⟩)
  have d : ¬ fails v E k i := fun q => ek.not_ge (right E ⟨et,q⟩)
  have pairedE : paired v A E := by
    have c := b.2.1.2.2.trans et
    have h := w.2.1
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨e,⟨h.1.trans gain,floor.le,c⟩,a,d⟩
    exact ⟨e,⟨floor,h.2.1.trans gain.le,c⟩,d,a⟩
  have eq := le_antisymm (top E pairedE) et
  refine ⟨E,pairedE,eq,?_,fun D h l => (cap D h l).trans_lt gain⟩
  have clear : ¬ (fails v E 2 0 ∨ fails v E 2 1) := by
    intro fail
    have ht : own v 2 E < own v 2 H := eq.trans_lt w.2.2
    have lim (D) (h : inside v A D) (t : own v 2 E < own v 2 D) :=
      cap D h (et.trans_lt t)
    exact gain.not_ge (MannaThird.geometry v A hs E pairedE fail i k order H f w.2.1 ht lim rich).2.2.2.2.1
  intro j r
  fin_cases j
  · exact clear (Or.inl r)
  · exact clear (Or.inr r)
  exact lt_irrefl _ r.1
