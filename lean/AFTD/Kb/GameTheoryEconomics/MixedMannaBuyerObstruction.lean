import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NotMixedMannaRemainingBuyer
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowOfSelectingBuyer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowOfRemaining

/-!
# mixed_manna_buyer_obstruction

Topic: fair_division   Node: dab0aee29429

Provenance: original. Related work: OP-13, IN-3183. Price-window approach to three-agent additive mixed manna, arXiv:1807.10684. Experiments 86213, 86240, 86242, 86244–86246, 86270.

There exist a real additive profile v for three agents and eighteen items (MannaCases.V 18) and four assignments A indexed by two bits (MannaWindow.Corners 18) satisfying three conditions simultaneously. First, MannaBuyer.residual v 0 1 A holds, including the four exclusions, with moving good 0 and moving chore 1. Second, MannaWindow.rescue v A holds, meaning there exists an integral Pareto-efficient EF1 allocation meeting the three corner floors. Third, for every buyer k in Fin 3, MannaBuyer.works v 0 1 A k fails. No choice admits an allocation satisfying the floors and actual EF1 with remaining items won at the highest nonbuyer bids and all agents satisfying bundle demand, even allowing the opposite price shifts on jointly owned pivots.
-/

namespace MannaBlocks
open Finset MixedManna MannaWindow MannaBuyer

theorem fairE : fair v E := by
  have f : ∀ i j, evalB E i j ≤ evalB E i i ∨
      ∃ t ∈ allocation_bundle E i ∪ allocation_bundle E j,
       evalB E i j - (if E t = j then item (bids i) t else 0) ≤
       evalB E i i - (if E t = i then item (bids i) t else 0) := by decide +kernel
  intro i j
  rcases f i j with r|⟨t,h,t1⟩
  · left
    rw [cv,cv]
    exact_mod_cast r
  refine Or.inr ⟨t,h,?_⟩
  rw [erase_value,erase_value,cv,cv]
  unfold v
  exact_mod_cast t1

theorem total_counts (B : Alloc) (S : Finset G) :
    (allocation_bundle B 0 ∩ S).card + (allocation_bundle B 1 ∩ S).card +
    (allocation_bundle B 2 ∩ S).card = S.card := by
  have e (i : I) : allocation_bundle B i ∩ S = S.filter (fun t => B t = i) := by
    ext
    simp [allocation_bundle,and_comm]
  have h := sum_card_fiberwise_eq_card_filter S univ B
  rw [Fin.sum_univ_three] at h
  simpa [e,add_assoc] using h

def fixedVal (g c d i : I) : ℤ :=
  (if g = i then bids i 0 else 0) + (if c = i then bids i 1 else 0) +
  (if d = i then bids i 2 else 0)

theorem rigid (g c d : I) (x0 x1 x2 y0 y1 y2 : ℕ)
    (hx : x0 + x1 + x2 = 5) (hy : y0 + y1 + y2 = 10)
    (t0 t1 t2 : ℤ)
    (e0 : t0 = fixedVal g c d 0 + x0*9990 + y0*9500)
    (e1 : t1 = fixedVal g c d 1 + x1*9989 + y1*10000)
    (e2 : t2 = fixedVal g c d 2 + x2*9600 + y2*9990)
    (w0 : 49950 ≤ t0) (w1 : 60000 ≤ t1) (w2 : -10 ≤ t2) :
    t0 = 49950 ∧ t1 = 60000 ∧ t2 = -10 := by
  have table : ∀ g c d, fixedVal g c d 0 + fixedVal g c d 1 + fixedVal g c d 2 ≤ -40000 ∧
      (-40010 ≤ fixedVal g c d 0 + fixedVal g c d 1 + fixedVal g c d 2 →
        (g = 0 ∨ g = 2) ∧ (c = 1 ∨ c = 2) ∧ (d = 0 ∨ d = 1)) := by decide +kernel
  obtain ⟨s,r⟩ := table g c d
  have loss : (x1 : ℤ) + 390*x2 + 500*y0 + 10*y2 ≤ 10 := by omega
  obtain ⟨a,b,f⟩ := r (by omega)
  have r0 : ∀ a b f, fixedVal a b f 0 =
      (if a = 0 then 79941 else 0) + (if b = 0 then -300000 else 0) +
      (if f = 0 then -30001 else 0) := by decide +kernel
  have r1 : ∀ a b f, fixedVal a b f 1 =
      (if a = 1 then 79741 else 0) + (if b = 1 then -89941 else 0) +
      (if f = 1 then -30000 else 0) := by decide +kernel
  have r2 : ∀ a b f, fixedVal a b f 2 =
      (if a = 2 then 79941 else 0) + (if b = 2 then -89941 else 0) +
      (if f = 2 then -40000 else 0) := by decide +kernel
  rw [r0] at e0
  rw [r1] at e1
  rw [r2] at e2
  have rx : x2 = 0 := by omega
  have ry : y0 = 0 := by omega
  have rt : y2 = 0 ∨ y2 = 1 := by omega
  clear s r table r0 r1 r2
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rcases f with rfl|rfl <;>
    rcases rt with rfl|rfl <;> simp (config := { decide := true }) [rx,ry] at e0 e1 e2 <;> omega

theorem valE :
    evalB E 0 0 = 49950 ∧ evalB E 1 1 = 60000 ∧ evalB E 2 2 = -10 := by decide +kernel

theorem efficientE : efficient v E := by
  rintro ⟨B,h,i,s⟩
  have weak (j : I) : evalB E j j ≤ evalB B j j := by
    have t := h j
    rw [cv,cv] at t
    exact_mod_cast t
  rw [cv,cv] at s
  have t : evalB E i i < evalB B i i := by exact_mod_cast s
  have hx : (bag B 0).x + (bag B 1).x + (bag B 2).x = 5 :=
    (total_counts B X).trans (by decide +kernel)
  have hy : (bag B 0).y + (bag B 1).y + (bag B 2).y = 10 :=
    (total_counts B Y).trans (by decide +kernel)
  have eq (j : I) : evalB B j j = fixedVal (B 0) (B 1) (B 2) j +
      (bag B j).x * bids j 3 + (bag B j).y * bids j 4 := by
    simp [evalB,bag,tally,fixedVal,dot,allocation_bundle]
  obtain ⟨w0,w1,w2⟩ := valE
  obtain ⟨e0,e1,e2⟩ := rigid (B 0) (B 1) (B 2) _ _ _ _ _ _ hx hy
    (evalB B 0 0) (evalB B 1 1) (evalB B 2 2) (eq 0) (eq 1) (eq 2)
    (w0.ge.trans (weak 0)) (w1.ge.trans (weak 1)) (w2.ge.trans (weak 2))
  fin_cases i
  · exact t.ne (w0.trans e0.symm)
  · exact t.ne (w1.trans e1.symm)
  exact t.ne (w2.trans e2.symm)

theorem saved : rescue v A := by
  obtain ⟨a,_,_,b,c⟩ := levels
  obtain ⟨h,j,l⟩ := valE
  refine ⟨E,fairE,efficientE,?_,?_,?_⟩
  · rw [cv,cv,a,h]
  · rw [cv,cv,b,j]
    norm_num
  rw [cv,cv,c,l]
  norm_num
end MannaBlocks

theorem mixed_manna_buyer_obstruction :
    ∃ (v : MannaCases.V 18) (A : MannaWindow.Corners 18),
      MannaBuyer.residual v 0 1 A ∧ MannaWindow.rescue v A ∧
        ∀ k, ¬ MannaBuyer.works v 0 1 A k := by
  exact ⟨MannaBlocks.v,MannaBlocks.A,MannaBlocks.qualifies,MannaBlocks.saved,MannaBlocks.refute⟩
