import AFTD.Prelude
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
# mixed_manna_last_paired_barrier

Topic: fair_division   Node: 2f77d777cd40

Provenance: helper lemma. OP-13, IN-3265. Necessary configuration for an outgoing failure at a highest paired level in the approach of mixed_manna_last_paired_level. Uses the supported-square and opposite-failure lemmas.

In a common-sign supported square with strict pivot signs and the prescribed failure pattern, let B be any efficient point in the first-step region attaining the highest center utility under mutual EF1 on the leaves, and suppose 2 has an outgoing EF1 failure at B. Then some leaf order i,k has the one-way property above this level. There is a higher efficient H in the region maximizing the utility of i over all points in that higher region. Suppose one third of the value of all items to k meets k's first-step floor, strictly for 0 and weakly for 1. Then 2 does not fail toward i at B and fails toward k, k's value of i's bundle at B misses the same floor, and k's value of the center bundle at H meets the floor. Utility of i at B is at most that at H and utility of k at H is strictly below that at B.
-/

namespace MannaThird
open MannaWindow MannaBoundary MannaCycle MannaSplit MixedManna MannaCrest MannaPayer Finset
variable {m : ℕ}
set_option maxHeartbeats 2000000

def meets (v : Profile m) (A : Corners m) (k : Fin 3) (u : ℝ) : Prop :=
  if k = 0 then own v 0 (A false false) < u else own v 1 (A true true) ≤ u

theorem up {v : Profile m} {A : Corners m} {k : Fin 3} {x y : ℝ}
    (h : meets v A k x) (a : x ≤ y) : meets v A k y := by
  unfold meets at *
  split_ifs at h ⊢
  · exact h.trans_le a
  exact h.trans a

theorem parts (v : Profile m) (i k j : Fin 3) (ik : i ≠ k) (kj : k ≠ j) (ji : j ≠ i)
    (D : Assignment m) (f : fails v D i k) :
    ∃ W, own v i D < value v W i i ∧ own v i D < value v W i k ∧
      own v j W = own v j D ∧
      value v W k i + value v W k k = value v D k i + value v D k k := by
  have ex : ∃ d, (D d = i ∧ v i d < 0) ∨ (D d = k ∧ 0 < v i d) := by
    by_contra! bad
    apply f.1.not_ge
    simp only [value,allocation_bundle,sum_filter]
    apply sum_le_sum
    intro d _
    by_cases a : D d = i
    · simp [a,ik,(bad d).1 a]
    by_cases b : D d = k
    · simp [b,ik.symm,(bad d).2 b]
    simp [a,b]
  obtain ⟨d,hd⟩ := ex
  have cost := MannaPayer.eraseFail v D i k f d
  rcases hd with ⟨di,n⟩|⟨dk,n⟩
  · refine ⟨Function.update D d k,?_⟩
    simp [di,ik] at cost
    simp only [own,change_owner,mute_value,di]
    simp [ik,ik.symm,ji.symm,kj]
    constructor <;> linarith
  refine ⟨Function.update D d i,?_⟩
  simp [dk,ik.symm] at cost
  simp only [own,change_owner,mute_value,dk]
  simp [ik,ik.symm,ji.symm,kj]
  constructor <;> linarith

theorem divide (v : Profile m) (A : Corners m) (i k j : Fin 3)
    (ik : i ≠ k) (kj : k ≠ j) (ji : j ≠ i)
    (D : Assignment m) (f : fails v D i k)
    (avg : meets v A k ((value v D k i + value v D k k) / 2)) :
    ∃ E, own v i D < own v i E ∧ meets v A k (own v k E) ∧ own v j E = own v j D := by
  obtain ⟨W,a,b,u,r⟩ := parts v i k j ik kj ji D f
  rcases le_total (value v W k i) (value v W k k) with c|c
  · exact ⟨W,a,up avg (by unfold own; linarith only [r,c]),u⟩
  let E := Equiv.swap i k ∘ W
  have bi : allocation_bundle E i = allocation_bundle W k := by
    simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap i k) W k
  have bk : allocation_bundle E k = allocation_bundle W i := by
    simpa only [Equiv.swap_apply_left] using bundle_relabel (Equiv.swap i k) W i
  have bj : allocation_bundle E j = allocation_bundle W j := by
    simpa only [Equiv.swap_apply_of_ne_of_ne ji kj.symm] using bundle_relabel (Equiv.swap i k) W j
  have z : meets v A k (value v W k i) := up avg (by linarith only [r,c])
  exact ⟨E,by simpa only [own,value,bi] using b,by simpa only [own,value,bk] using z,
    by simpa only [own,value,bj] using u⟩

theorem three (v : Profile m) (A : Corners m) (k : Fin 3) (x y z : ℝ)
    (e : x + y + z = ∑ d, v k d)
    (m3 : meets v A k ((∑ d, v k d)/3)) (n : ¬ meets v A k z) :
    meets v A k ((x+y)/2) := by
  have lo : z < (∑ d, v k d)/3 := lt_of_not_ge (fun h => n (up m3 h))
  exact up m3 (by linarith only [lo,e])

theorem geometry (v : Profile m) (A : Corners m) (hs : same v)
    (B : Assignment m) (b : paired v A B) (fail : fails v B 2 0 ∨ fails v B 2 1)
    (i k : Fin 3) (order : (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0))
    (H : Assignment m) (f : fails v H i k) (h : inside v A H) (t : own v 2 B < own v 2 H)
    (cap : ∀ D, inside v A D → own v 2 B < own v 2 D → own v i D ≤ own v i H)
    (rich : meets v A k ((∑ d, v k d)/3)) :
    ¬ fails v B 2 i ∧ fails v B 2 k ∧ ¬ meets v A k (value v B k i) ∧
      meets v A k (value v H k 2) ∧ own v i B ≤ own v i H ∧ own v k H < own v k B := by
  have ik : i ≠ k := by rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have k2 : k ≠ 2 := by rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have i2 : i ≠ 2 := by rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have enter (W D : Assignment m) (w : inside v A W)
      (u : own v i W ≤ own v i D) (r : meets v A k (own v k D)) (z : own v 2 B < own v 2 D) :
      inside v A D := by
    have l := b.2.1.2.2.trans z.le
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨w.1.trans_le u,r,l⟩
    exact ⟨r,w.2.1.trans u,l⟩
  have neh : meets v A k (value v H k 2) := by
    by_contra n
    have e : value v H k i + value v H k k + value v H k 2 = ∑ d, v k d := by
      rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact MannaCrest.total v H 1
      rw [add_comm (value v H 0 1)]
      exact MannaCrest.total v H 0
    obtain ⟨D,d0,d1,d2⟩ := MannaThird.divide v A i k 2 ik k2 i2.symm H f (three v A k _ _ _ e rich n)
    have u := t.trans_eq d2.symm
    exact d0.not_ge (cap D (enter H D h d0.le d1 u) u)
  obtain ⟨W,w,w0,w1⟩ := MannaCrest.flip v H i k 2 ik k2 i2.symm f
  have ban (D : Assignment m) (z : own v 2 D = own v 2 B)
      (fund : meets v A k (own v k D)) : ¬ fails v D 2 i := by
    intro bad
    obtain ⟨C,ci,c2,ck⟩ := crossing v hs i 2 k i2 k2.symm ik.symm W D w bad
    rw [w0] at ci
    rw [z] at c2
    rw [w1] at ck
    have r : meets v A k (own v k C) := by
      rcases le_total (value v H k 2) (own v k D) with l|l
      · rw [min_eq_left l] at ck
        exact up neh ck
      rw [min_eq_right l] at ck
      exact up fund ck
    exact ci.not_ge (cap C (enter H C h ci.le r c2) c2)
  have mb : meets v A k (own v k B) := by
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact b.2.1.2.1
    exact b.2.1.1
  have ni := ban B rfl mb
  have fk : fails v B 2 k := by
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact fail.resolve_left ni
    exact fail.resolve_right ni
  have small : ¬ meets v A k (value v B k i) := by
    intro a
    obtain ⟨D,d,d2,dk⟩ := MannaCrest.flip v B 2 k i k2.symm ik.symm i2 fk
    exact ban D d2 (dk.symm ▸ a) d
  have e : value v B k 2 + value v B k k + value v B k i = ∑ d, v k d := by
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith only [MannaCrest.total v B 1,MannaCrest.total v B 0]
  obtain ⟨D,d2,dk,di⟩ := MannaThird.divide v A 2 k i k2.symm ik.symm i2 B fk (three v A k _ _ _ e rich small)
  have cmp : own v i B ≤ own v i H := di.ge.trans (cap D (enter B D b.2.1 di.ge dk d2) d2)
  refine ⟨ni,fk,small,neh,cmp,?_⟩
  by_contra! other
  refine b.1 ⟨H,?_,2,t⟩
  intro j
  rcases MannaGuards.cover i k 2 j ik k2 i2.symm with rfl|rfl|rfl
  · exact cmp
  · exact other
  exact t.le
end MannaThird

open MannaWindow MannaBoundary MannaCycle MannaSplit MixedManna MannaCrest MannaThird Finset

theorem mixed_manna_last_paired_barrier (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (g c : Fin m) (A : Corners m) (hs : same v)
    (h : cell v g c A) (pg : 0 < v 2 g) (qc : v 2 c < 0) (pat : pattern v A)
    (B : Assignment m) (b : paired v A B)
    (top : ∀ D, paired v A D → own v 2 D ≤ own v 2 B)
    (fail : fails v B 2 0 ∨ fails v B 2 1) :
    ∃ (i k : Fin 3) (H : Assignment m),
      ((i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0)) ∧ oneWay v A (own v 2 B) i k ∧
      efficient v H ∧ inside v A H ∧ own v 2 B < own v 2 H ∧
      (∀ D, inside v A D → own v 2 B < own v 2 D → own v i D ≤ own v i H) ∧
      (meets v A k ((∑ d, v k d)/3) →
        ¬ fails v B 2 i ∧ fails v B 2 k ∧ ¬ meets v A k (value v B k i) ∧
        meets v A k (value v H k 2) ∧ own v i B ≤ own v i H ∧ own v k H < own v k B) := by
  obtain ⟨u,⟨L,po,s,hu⟩,_,safe,_⟩ := mixed_manna_center_safe m v g c A hs h pg qc pat
  have step : own v 2 B < own v 2 L := by
    by_contra! k
    have r := safe B b.2.1 (hu.trans k)
    exact fail.elim (r 0) (r 1)
  let R := fun D => efficient v D ∧ inside v A D ∧ own v 2 B < own v 2 D
  have ne : ∃ D, R D := ⟨L,po,s,step⟩
  have side : ∃ i k, ((i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0)) ∧ oneWay v A (own v 2 B) i k := by
    rcases MannaCrest.pin v A hs _ ne top with l|r
    · exact ⟨0,1,Or.inl ⟨rfl,rfl⟩,l⟩
    exact ⟨1,0,Or.inr ⟨rfl,rfl⟩,r⟩
  obtain ⟨i,k,order,dir⟩ := side
  obtain ⟨H,w,hi⟩ := chooseMax R (own v i) ne
  have cap (D) (d : inside v A D) (t : own v 2 B < own v 2 D) : own v i D ≤ own v i H := by
    obtain ⟨E,e,a⟩ := improve v D
    exact (a i).trans (hi E ⟨e,⟨d.1.trans_le (a 0),d.2.1.trans (a 1),d.2.2.trans (a 2)⟩,t.trans_le (a 2)⟩)
  exact ⟨i,k,H,order,dir,w.1,w.2.1,w.2.2,cap,MannaThird.geometry v A hs B b fail i k order
    H (dir.1 H w.1 w.2.1 w.2.2) w.2.1 w.2.2 cap⟩
