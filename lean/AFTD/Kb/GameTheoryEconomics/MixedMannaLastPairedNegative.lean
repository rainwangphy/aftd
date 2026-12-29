import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaLastPairedClosed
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
# mixed_manna_last_paired_negative

Topic: fair_division   Node: 888b18484e73

Provenance: helper lemma. OP-13, IN-3265. Last-level proof using the nonpositive row totals forced by absence of a nonnegative feasible triple.

With common weak item signs let B be a highest paired allocation at center utility t. Suppose strictly higher efficient points meeting the floors exist and all fail in the leaf direction i to k. Assume the total value in row k is nonpositive and a third of it meets k's floor. If every paired allocation at t has an outgoing center failure, then every allocation with k meeting its floor and the center reaching at least t gives i strictly negative utility. No efficiency or floor on i is required in this conclusion.
-/

open MannaWindow MannaBoundary MannaCycle MannaSplit MixedManna MannaCrest MannaThird Finset

theorem mixed_manna_last_paired_negative (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (A : Corners m) (hs : same v) (B : Assignment m) (b : paired v A B)
    (top : ∀ D, paired v A D → own v 2 D ≤ own v 2 B)
    (i k : Fin 3) (order : (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0))
    (rich : meets v A k ((∑ d, v k d)/3))
    (ne : ∃ D, efficient v D ∧ inside v A D ∧ own v 2 B < own v 2 D)
    (dir : ∀ D, efficient v D → inside v A D → own v 2 B < own v 2 D → fails v D i k)
    (tot : (∑ d, v k d) ≤ 0)
    (blocked : ∀ E, paired v A E → own v 2 E = own v 2 B →
      fails v E 2 0 ∨ fails v E 2 1) :
    ∀ D, own v 2 B ≤ own v 2 D → meets v A k (own v k D) → own v i D < 0 := by
  let R := fun D => efficient v D ∧ inside v A D ∧ own v 2 B < own v 2 D
  obtain ⟨H,w,hi⟩ := chooseMax R (own v i) ne
  have cap (D) (d : inside v A D) (t : own v 2 B < own v 2 D) : own v i D ≤ own v i H := by
    obtain ⟨E,e,a⟩ := improve v D
    exact (a i).trans (hi E ⟨e,⟨d.1.trans_le (a 0),d.2.1.trans (a 1),d.2.2.trans (a 2)⟩,t.trans_le (a 2)⟩)
  have f := dir H w.1 w.2.1 w.2.2
  have ik : i ≠ k := by rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have k2 : k ≠ 2 := by rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have i2 : i ≠ 2 := by rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have emptyK : meets v A k 0 := up rich (by linarith)
  have enter (D : Assignment m) (z : own v 2 B ≤ own v 2 D) (kD : meets v A k (own v k D))
      (u : own v i H ≤ own v i D) : inside v A D := by
    have d := b.2.1.2.2.trans z
    have p := w.2.1
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨p.1.trans_le u,kD,d⟩
    exact ⟨kD,p.2.1.trans u,d⟩
  have merge (D : Assignment m) (d : 0 ≤ own v i D) (q : fails v D i k) :
      ∃ L, own v i D < own v i L ∧ own v 2 L = own v 2 D ∧ meets v A k (own v k L) := by
    obtain ⟨L,li,lk,l2⟩ := transfer v D i k ik (allocation_bundle D k) (Subset.rfl)
    change own v i L = own v i D + value v D i k at li
    change own v k L = own v k D - own v k D at lk
    rw [sub_self] at lk
    exact ⟨L,li.symm ▸ lt_add_of_pos_right _ (d.trans_lt q.1),l2 2 i2.symm k2.symm,lk.symm ▸ emptyK⟩
  have neg : own v i H < 0 := by
    by_contra! n
    obtain ⟨L,a,c,r⟩ := merge H n f
    have t := w.2.2.trans_eq c.symm
    exact a.not_ge (cap L (enter L t.le r a.le) t)
  intro D d kd
  by_contra! dn
  let T := fun W : Assignment m => own v 2 B ≤ own v 2 W ∧ meets v A k (own v k W)
  obtain ⟨L,l,maxL⟩ := chooseMax T (own v i) ⟨D,d,kd⟩
  obtain ⟨E,e,u⟩ := improve v L
  have pos := dn.trans ((maxL D ⟨d,kd⟩).trans (u i))
  have gain := neg.trans_le pos
  have et := l.1.trans (u 2)
  have ek := up l.2 (u k)
  have en := enter E et ek gain.le
  have eq := le_antisymm (le_of_not_gt fun t => gain.not_ge (cap E en t)) et
  have forward : ¬ fails v E i k := by
    intro q
    obtain ⟨W,a,c,r⟩ := merge E pos q
    exact a.not_ge ((maxL W ⟨et.trans c.ge,r⟩).trans (u i))
  have back : ¬ fails v E k i := by
    intro q
    have weak : (if k = 0 then own v 0 (A false false) else own v 1 (A true true)) ≤ own v k E := by
      unfold meets at ek
      split_ifs at ek ⊢
      · exact ek.le
      exact ek
    obtain ⟨W,p,z,s,_⟩ := mixed_manna_last_paired_closed m v A hs B b top i k order rich ne dir
      ⟨E,et,weak,q⟩
    exact (blocked W p z).elim (s 0) (s 1)
  have pe : paired v A E := by
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨e,en,forward,back⟩
    exact ⟨e,en,back,forward⟩
  have ht : own v 2 E < own v 2 H := eq.trans_lt w.2.2
  have lim (W) (h : inside v A W) (t : own v 2 E < own v 2 W) :=
    cap W h (et.trans_lt t)
  exact gain.not_ge (MannaThird.geometry v A hs E pe (blocked E pe eq) i k order H f w.2.1 ht lim rich).2.2.2.2.1
