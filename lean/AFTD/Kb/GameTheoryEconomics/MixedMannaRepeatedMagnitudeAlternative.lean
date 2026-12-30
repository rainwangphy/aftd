import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointMinimaxAlternative
import AFTD.Kb.GameTheoryEconomics.MixedMannaTwoQuotaFailures
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowPayer
import AFTD.Kb.GameTheoryEconomics.MixedMannaCutPartition
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfForwardCuts
import AFTD.Kb.GameTheoryEconomics.MixedMannaIncomingSwitch
import AFTD.Kb.GameTheoryEconomics.MixedMannaProtectedPair
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfStageTriangle
import AFTD.Kb.GameTheoryEconomics.MixedMannaNoReverseStages
import AFTD.Kb.GameTheoryEconomics.MixedMannaComplaintPath
import AFTD.Kb.GameTheoryEconomics.MixedMannaQualifiedEndpoint
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimaxFrontier
import AFTD.Kb.GameTheoryEconomics.MixedMannaPrescribedAgentMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaLastPairedBarrier
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepTop
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaVacantBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# mixed_manna_repeated_magnitude_alternative

Topic: fair_division   Node: cf000cc3c3b5

Provenance: original. Related work: IN-3505. OP-13, arXiv:1807.10684, Theorem 2 for two agents. See state/campaigns/manna3505/NOTES.md. Strengthens the joint minimax alternative for profiles with one row separating all universal chore magnitudes from all other items. Uses mixed_manna_joint_minimax_alternative and ef1_po_mixed_manna_vacant_bundle. Compare arXiv:2607.17811, Theorem 4.3 for fractional efficiency and arXiv:2612.15762 §7 for two types.

Consider three agents and a finite set of indivisible items. Each agent has additive real values of arbitrary sign. An assignment allocates every item to one of the agents. The minimax share in a row is the minimum, over all assignments, of the maximum of the values of the three bundles evaluated in that row. Pareto efficiency excludes another assignment that weakly increases every agent's own utility and strictly increases at least one. For every such profile at least one of the following three alternatives holds. (1) Some Pareto efficient assignment satisfies EF1. This means that for each ordered pair, the first weakly prefers its own bundle to the second bundle, either already or after deleting one item in total from the two bundles. (2) Some Pareto efficient assignment gives every agent at least its own minimax share, with strict improvement over the share for at least two distinct agents. (3) For each agent r there are distinct items x and y, possibly depending on r, such that every agent assigns strictly negative value to x and the absolute values of x and y in row r are equal.
-/

namespace MannaPrices
open MannaBoundary MannaSplit MannaLink MannaTrack MannaGuarantee MannaSweep MannaFull MixedManna Finset
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B C : Assignment m} {t : Fin 3 → ℝ}
set_option maxHeartbeats 1300000

def twice (v : Profile m) :=
  ∃ A, efficient v A ∧ (∀ i, quota v i A) ∧ ∃ i j, i ≠ j ∧
    (∃ D, ∀ l, value v D i l < own v i A) ∧ (∃ D, ∀ l, value v D j l < own v j A)

def repeated (v : Profile m) (j : Fin 3) :=
  ∃ x y, x ≠ y ∧ (∀ l, v l x < 0) ∧ |v j x| = |v j y|

structure Tight (v : Profile m) (t : Fin 3 → ℝ) : Prop where
  no : ¬ ∃ A, fair v A ∧ efficient v A
  cov : ∀ i, covers v i (t i)
  floorPart : ∀ i, ∃ D, ∀ l, value v D i l ≤ t i
  one : ∀ D, (∀ i, t i ≤ own v i D) → ∀ i j, i ≠ j → t i < own v i D → t j < own v j D → False

lemma make (hn : ¬ ∃ A, fair v A ∧ efficient v A) (h : ¬ twice v) :
    ∃ t, Tight v t := by
  choose t c p using fun i => minimum v i
  refine ⟨t,hn,c,p,?_⟩
  intro D q i j ij hi hj
  obtain ⟨X,e,u⟩ := improve v D
  obtain ⟨Y,y⟩ := p i
  obtain ⟨Z,z⟩ := p j
  apply h
  refine ⟨X,e,?_,i,j,ij,⟨Y,fun l => ((y l).trans_lt hi).trans_le (u i)⟩,
    ⟨Z,fun l => ((z l).trans_lt hj).trans_le (u j)⟩⟩
  intro l
  obtain ⟨W,w⟩ := p l
  exact ⟨W,fun r => ((w r).trans (q l)).trans (u l)⟩

lemma Tight.negative (h : Tight v t) (i : Fin 3) : t i < 0 := by
  by_contra! hi
  apply h.no
  apply ef1_po_mixed_manna_vacant_bundle m v i
  intro D S s
  obtain ⟨l,r⟩ := h.cov i D
  exact .inl ((hi.trans r).trans (s l))

lemma Tight.noTwo (h : Tight v t) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (di : t i < own v i A) (dj : t j < own v j A) (dk : t k ≤ own v k A) : False := by
  refine h.one A ?_ i j ij di dj
  intro z
  rcases MannaGuards.cover i j k z ij jk ki with u|u|u <;> subst z
  · exact di.le
  · exact dj.le
  · exact dk

structure Start (v : Profile m) (t : Fin 3 → ℝ) (i j k : Fin 3) (A : Assignment m) : Prop where
  eff : efficient v A
  bad : fails v A i j
  src : own v i A = t i
  high : t j < own v j A
  out : own v k A = t k
  low : value v A i j ≤ 0

lemma Tight.start (h : Tight v t) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (r : record v i j) : ∃ A, Start v t i j k A := by
  obtain ⟨X,e,q,⟨D,d⟩,b⟩ := r
  have sufficient (l) : t l ≤ own v l X := by
    obtain ⟨F,s⟩ := q l
    obtain ⟨z,u⟩ := h.cov l F
    exact u.trans (s z)
  obtain ⟨z,u⟩ := h.cov j D
  have hj := u.trans_lt (d z)
  have hi := le_antisymm (le_of_not_gt fun l => h.one X sufficient i j ij l hj) (sufficient i)
  have hk := le_antisymm (le_of_not_gt fun l => h.one X sufficient j k jk hj l) (sufficient k)
  have nf : ¬ fair v X := fun l => h.no ⟨X,l,e⟩
  unfold fair at nf
  push Not at nf
  obtain ⟨s,l,f,g⟩ := nf
  have fail : fails v X s l := ⟨f,g⟩
  obtain ⟨eq,eq'⟩ := b s l fail
  subst s l
  refine ⟨X,e,fail,hi,hj,hk,?_⟩
  by_contra! pos
  obtain ⟨P,a,c,w⟩ := MannaVacant.pool v X ij jk ki
  exact h.noTwo ij jk ki (hi.symm.trans_lt ((lt_add_of_pos_right _ pos).trans_eq a.symm))
    ((h.negative _).trans_eq c.symm) (hk.symm.trans w.symm).le

lemma Start.erased (a : Start v t i j k A) (ij : i ≠ j) {x : Fin m} (hx : A x = i) :
    own v i A - v i x < 0 := by
  have e := MannaPayer.eraseFail v A i j a.bad x
  simp only [hx,if_true,if_neg ij,sub_zero] at e
  exact e.trans_le a.low

lemma exists_neg_of_sum_neg {S : Finset (Fin m)} {f : Fin m → ℝ} (lt : (∑ x ∈ S, f x) < 0) :
    ∃ x ∈ S, f x < 0 := by
  by_contra! h
  exact lt.not_ge (sum_nonneg h)

lemma Start.two (a : Start v t i j k A) (ij : i ≠ j) :
    ∃ w z, w ≠ z ∧ A w = i ∧ v i w < 0 ∧ A z = i ∧ v i z < 0 := by
  have lt : (∑ x ∈ allocation_bundle A i, v i x) < 0 := a.bad.1.trans_le a.low
  obtain ⟨w,hw,r⟩ := exists_neg_of_sum_neg lt
  have aw := (mem_filter.mp hw).2
  have l : (∑ x ∈ (allocation_bundle A i).erase w, v i x) < 0 := by
    rw [sum_erase_eq_sub hw]
    exact a.erased ij aw
  obtain ⟨z,hz,u⟩ := exists_neg_of_sum_neg l
  obtain ⟨zw,p⟩ := mem_erase.mp hz
  exact ⟨w,z,zw.symm,aw,r,(mem_filter.mp p).2,u⟩

lemma universal (p : efficient v A) {x : Fin m} (a : A x = i) (h : v i x < 0) :
    ∀ l, v l x < 0 := by
  intro l
  by_contra! b
  have ne : i ≠ l := by rintro rfl; exact h.not_ge b
  apply p
  refine ⟨Function.update A x l,?_,i,?_⟩
  · intro z
    rw [change_owner,mute_value,a]
    by_cases zi : i = z
    · subst z
      simp only [if_true,if_neg ne.symm]
      linarith only [h]
    by_cases zl : l = z
    · subst z
      simp only [if_neg ne,if_true]
      linarith only [b]
    simp [zi,zl]
  · rw [change_owner,mute_value,a]
    simp only [if_true,if_neg ne.symm]
    linarith only [h]

lemma adverse (h : Tight v t) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : Start v t i j k A) (b : Start v t j k i B) :
    ∃ x, A x = j ∧ ∀ l, v l x < 0 := by
  by_cases low : own v j A < 0
  · obtain ⟨x,u,w⟩ := exists_neg_of_sum_neg
      (show (∑ y ∈ allocation_bundle A j, v j y) < 0 from low)
    have q := (mem_filter.mp u).2
    exact ⟨x,q,universal a.eff q w⟩
  obtain ⟨x,_,_,q,r,_⟩ := b.two jk
  have neg := universal b.eff q r
  refine ⟨x,?_,neg⟩
  by_contra ne
  let P := Function.update A x j
  have val (l) : own v l P = own v l A - (if A x = l then v l x else 0) +
      (if j = l then v l x else 0) := by simp only [P,own,change_owner,mute_value]
  have high : t j < own v j P := by
    rw [val,if_neg ne,if_pos rfl]
    linarith only [b.src,b.erased jk q,le_of_not_gt low]
  rcases MannaGuards.cover i j k (A x) ij jk ki with u|u|u
  · have pi : t i < own v i P := by
      rw [val,if_pos u,if_neg ij.symm]
      linarith only [a.src,neg i]
    have pk : t k ≤ own v k P := by rw [val,u,if_neg ki.symm,if_neg jk]; simpa using a.out.ge
    exact h.noTwo ij jk ki pi high pk
  · exact ne u
  · have pk : t k < own v k P := by
      rw [val,if_pos u,if_neg jk]
      linarith only [a.out,neg k]
    have pi : t i ≤ own v i P := by rw [val,u,if_neg ki,if_neg ij.symm]; simpa using a.src.ge
    exact h.noTwo jk ki ij high pk pi

lemma outside (h : Tight v t) (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : Start v t i j k A) (c : Start v t k i j C) : value v A j k < t j := by
  by_contra! low
  obtain ⟨P,f,u,w⟩ := MannaCrest.flip v A i j k ij jk ki a.bad
  obtain ⟨D,di,dk,dj⟩ := MannaCycle.crossing v hs i k j ki.symm jk.symm ij.symm P C f c.bad
  exact h.noTwo ki.symm jk.symm ij.symm ((u.trans a.src).symm.trans_lt di)
    (c.src.symm.trans_lt dk) ((le_min (low.trans_eq w.symm) c.out.ge).trans dj)

noncomputable def gain (v : Profile m) (A : Assignment m) (r i j : Fin 3) (x : Fin m) :=
  (if A x = j then v r x else 0) - (if A x = i then v r x else 0)

lemma gainTotal (v : Profile m) (A : Assignment m) (r i j : Fin 3) :
    (∑ x, gain v A r i j x) = value v A r j - value v A r i := by
  simp only [gain, value, allocation_bundle, sum_filter, sum_sub_distrib]

lemma toggle (v : Profile m) (A : Assignment m) (ij : i ≠ j) (jk : j ≠ k)
    (ki : k ≠ i) (S : Finset (Fin m)) :
    ∃ D : Assignment m, ∀ r,
      value v D r i = value v A r i + ∑ x ∈ S, gain v A r i j x ∧
      value v D r j = value v A r j - ∑ x ∈ S, gain v A r i j x ∧
      value v D r k = value v A r k := by
  let D : Assignment m := fun x =>
    if x ∈ S then (if A x = i then j else if A x = j then i else A x) else A x
  have es : S = univ.filter (fun x => x ∈ S) := by ext; simp
  refine ⟨D, fun r => ⟨?_, ?_, ?_⟩⟩
  · simp only [value, allocation_bundle, sum_filter]
    conv_rhs => rhs; rw [es, sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ S
    · by_cases hi : A x = i
      · simp [D, gain, hx, hi, ij, ij.symm]
      by_cases hj : A x = j <;> simp [D, gain, hx, hi, hj, ij.symm]
    simp [D, hx]
  · simp only [value, allocation_bundle, sum_filter]
    conv_rhs => rhs; rw [es, sum_filter]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ S
    · by_cases hi : A x = i
      · simp [D, gain, hx, hi, ij]
      by_cases hj : A x = j <;> simp [D, gain, hx, hi, hj, ij, ij.symm]
    simp [D, hx]
  · simp only [value, allocation_bundle, sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ S
    · by_cases hi : A x = i
      · simp [D, hx, hi, jk, ki.symm]
      by_cases hj : A x = j <;> simp [D, hx, hi, hj, ij.symm, jk, ki.symm]
    simp [D, hx]

lemma pairPriceAt {m : ℕ} (g p : Fin m → ℝ) (a b : ℝ)
    (ha : 0 < a) (ab : a ≤ b) (sm : ∀ x, g x < ∑ y, g y)
    (law : ∀ S : Finset (Fin m), 0 < ∑ x ∈ S, g x → (∑ x ∈ S, g x) < ∑ y, g y →
      (∑ x ∈ S, p x) = a ∨ (∑ x ∈ S, p x) = b)
    (ht : ∃ t, g t ≤ 0 ∧ p t < 0)
    (w z : Fin m) (ne : w ≠ z) (hw : 0 < g w) (hz : 0 < g z) :
    ∃ x y, (x = w ∨ x = z) ∧ x ≠ y ∧ 0 < g x ∧ 0 < g y ∧ p x = p y := by
  have one (x : Fin m) (hx : 0 < g x) : p x = a ∨ p x = b := by
    simpa only [sum_singleton] using
      law {x} (by simpa only [sum_singleton] using hx)
        (by simpa only [sum_singleton] using sm x)
  obtain ⟨t,gt,pt⟩ := ht
  have third (x r : Fin m) (xr : x ≠ r) (px : p x = a) (gr : 0 < g r) :
      ∃ y, x ≠ y ∧ r ≠ y ∧ 0 < g y := by
    have xt : x ≠ t := fun e => (pt.trans ha).ne ((congrArg p e).symm.trans px)
    have rt : r ≠ t := fun e => gr.not_ge ((congrArg g e).trans_le gt)
    have xm : x ∉ ({t} : Finset (Fin m)) := by simpa only [mem_singleton] using xt
    have low : (∑ y ∈ ({x,t} : Finset (Fin m)), g y) ≤ 0 := by
      by_contra! high
      have small : (∑ y ∈ ({x,t} : Finset (Fin m)), g y) < ∑ y, g y := by
        rw [sum_insert xm,sum_singleton]
        exact (add_le_of_nonpos_right gt).trans_lt (sm x)
      have pr := law {x,t} high small
      rw [sum_insert xm,sum_singleton,px] at pr
      rcases pr with eq|eq <;> linarith only [eq,pt,ab]
    let S : Finset (Fin m) := univ \ {x,t}
    have rs : r ∈ S := by simp [S,xr.symm,rt]
    have big : (∑ y, g y) ≤ ∑ y ∈ S, g y := by
      unfold S
      linarith only [low,sum_sdiff (subset_univ ({x,t} : Finset (Fin m))) (f := g)]
    have pos : 0 < ∑ y ∈ S.erase r, g y := by
      linarith only [big,sm r,sum_erase_add S g rs]
    have ex : ∃ y ∈ S.erase r, 0 < g y := by
      by_contra! hn
      exact pos.not_ge (Finset.sum_nonpos hn)
    obtain ⟨y,hy,gy⟩ := ex
    obtain ⟨yr,ys⟩ := mem_erase.mp hy
    have xy : x ≠ y := by
      intro e
      exact (mem_sdiff.mp ys).2 (mem_insert.mpr (Or.inl e.symm))
    exact ⟨y,xy,yr.symm,gy⟩
  by_cases same : p w = p z
  · exact ⟨w,z,Or.inl rfl,ne,hw,hz,same⟩
  have extra : ∃ y, w ≠ y ∧ z ≠ y ∧ 0 < g y := by
    rcases one w hw with pw|pw
    · exact third w z ne pw hz
    have pz := (one z hz).resolve_right (fun h => same (pw.trans h.symm))
    obtain ⟨y,zy,wy,gy⟩ := third z w ne.symm pz hw
    exact ⟨y,wy,zy,gy⟩
  obtain ⟨y,wy,zy,gy⟩ := extra
  have eq : p w = p y ∨ p z = p y := by
    rcases one w hw with pw|pw
    · have pz := (one z hz).resolve_left (fun h => same (pw.trans h.symm))
      exact (one y gy).imp (fun py => pw.trans py.symm) (fun py => pz.trans py.symm)
    · have pz := (one z hz).resolve_right (fun h => same (pw.trans h.symm))
      exact (one y gy).symm.imp (fun py => pw.trans py.symm) (fun py => pz.trans py.symm)
  rcases eq with h|h
  · exact ⟨w,y,Or.inl rfl,wy,hw,gy,h⟩
  · exact ⟨z,y,Or.inr rfl,zy,hz,gy,h⟩


lemma law (h : Tight v t) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : Start v t i j k A) (low : value v A j k < t j)
    (S : Finset (Fin m)) (pos : 0 < ∑ x ∈ S, gain v A i i j x)
    (step : (∑ x ∈ S, gain v A i i j x) < ∑ x, gain v A i i j x) :
    let p := ∑ x ∈ S, gain v A j i j x
    let d := own v j A - t j
    let b := t j - value v A j i
    d ≤ p ∧ p ≤ b ∧ (p = d ∨ p = b) := by
  obtain ⟨D,w⟩ := toggle v A ij jk ki S
  rw [gainTotal] at step
  have si : value v A i i = t i := a.src
  have di : t i < value v D i i := by linarith only [(w i).1,pos,si]
  have dj : t i < value v D i j := by linarith only [(w i).2.1,step,si]
  have dk : t k ≤ own v k D := ((w k).2.2.trans a.out).ge
  have r : value v D j j ≤ t j :=
    le_of_not_gt fun y => h.noTwo ij jk ki (A:=D) di y dk
  have s : value v D j i ≤ t j := by
    let P := Equiv.swap i j ∘ D
    have pi : allocation_bundle P i = allocation_bundle D j := by
      simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap i j) D j
    have pj : allocation_bundle P j = allocation_bundle D i := by
      simpa only [Equiv.swap_apply_left] using bundle_relabel (Equiv.swap i j) D i
    have pk : allocation_bundle P k = allocation_bundle D k := by
      simpa only [Equiv.swap_apply_of_ne_of_ne ki jk.symm] using bundle_relabel (Equiv.swap i j) D k
    by_contra! u
    apply h.noTwo ij jk ki (A:=P)
    · simpa only [own,value,pi] using dj
    · simpa only [own,value,pj] using u
    · simpa only [own,value,pk] using dk
  dsimp only [own]
  refine ⟨by linarith only [(w j).2.1,r],by linarith only [(w j).1,s],?_⟩
  obtain ⟨l,u⟩ := h.cov j D
  rcases MannaGuards.cover i j k l ij jk ki with q|q|q <;> subst l
  · right; linarith only [s,u,(w j).1]
  · left; linarith only [r,u,(w j).2.1]
  · exact (low.not_ge (u.trans_eq (w j).2.2)).elim

lemma findPair (h : Tight v t) (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k)
    (ki : k ≠ i) (a : Start v t i j k A) (b : Start v t j k i B) (c : Start v t k i j C) :
    repeated v j := by
  have low := outside h hs ij jk ki a c
  let g := gain v A i i j
  let p := gain v A j i j
  have sm (x) : g x < ∑ y, g y := by
    unfold g
    rw [gainTotal,gain]
    linarith only [MannaPayer.eraseFail v A i j a.bad x]
  obtain ⟨w,z,ne,aw,nw,az,nz⟩ := a.two ij
  have gw : 0 < g w := by simp [g,gain,aw,ij,nw]
  have gz : 0 < g z := by simp [g,gain,az,ij,nz]
  have q := law h ij jk ki a low {w} (by simpa using gw) (by simpa using sm w)
  obtain ⟨r,ar,nr⟩ := adverse h ij jk ki a b
  have gr : g r ≤ 0 := by simpa [g,gain,ar,ij.symm] using (nr i).le
  have pr : p r < 0 := by simpa [p,gain,ar,ij.symm] using nr j
  obtain ⟨x,y,u,e,_,gy,pxy⟩ := pairPriceAt g p (own v j A - t j) (t j - value v A j i)
    (sub_pos.mpr a.high) (q.1.trans q.2.1) sm (fun S l d => (law h ij jk ki a low S l d).2.2)
      ⟨r,gr,pr⟩ w z ne gw gz
  have nx : A x = i ∧ v i x < 0 := by
    rcases u with rfl|rfl
    · exact ⟨aw,nw⟩
    · exact ⟨az,nz⟩
  refine ⟨x,y,e,universal a.eff nx.1 nx.2,?_⟩
  rcases MannaGuards.cover i j k (A y) ij jk ki with l|l|l
  · simp only [p,gain,nx.1,l,if_neg ij,if_true,zero_sub,neg_inj] at pxy
    exact congrArg abs pxy
  · simp only [p,gain,nx.1,l,if_neg ij,if_neg ij.symm,if_true,zero_sub,sub_zero] at pxy
    exact (abs_neg _).symm.trans (congrArg abs pxy)
  · simp [g,gain,l,jk.symm,ki] at gy

lemma common (hs : MannaCycle.same v) (hn : ¬ ∃ A, fair v A ∧ efficient v A)
    (hh : ¬ twice v) (r : Fin 3) : repeated v r := by
  obtain ⟨t,h⟩ := make hn hh
  rcases mixed_manna_joint_minimax_alternative m v with q|⟨i,j,k,ij,jk,ki,x,y,z⟩
  · exact (hn q).elim
  obtain ⟨A,a⟩ := h.start ij jk ki x
  obtain ⟨B,b⟩ := h.start jk ki ij y
  obtain ⟨C,c⟩ := h.start ki ij jk z
  rcases MannaGuards.cover i j k r ij jk ki with l|l|l <;> subst r
  · exact findPair h hs ki ij jk c a b
  · exact findPair h hs ij jk ki a b c
  · exact findPair h hs jk ki ij b c a

lemma lowerTwice (v : Profile m) (x : twice (MannaUnify.clip v)) : twice v := by
  obtain ⟨A,p,q,i,j,ij,⟨D,d⟩,⟨E,e⟩⟩ := x
  have a := MannaUnify.clip_eq v A p
  have bound (B : Assignment m) (u l : Fin 3) :
      value v B u l ≤ value (MannaUnify.clip v) B u l :=
    sum_le_sum fun r _ => MannaUnify.clip_point_le v u r
  refine ⟨A,?_,?_,i,j,ij,⟨D,fun l => ((bound D i l).trans_lt (d l)).trans_eq (a i)⟩,
    ⟨E,fun l => ((bound E j l).trans_lt (e l)).trans_eq (a j)⟩⟩
  · rintro ⟨B,h,l,u⟩
    exact p ⟨B,fun z => (a z).trans_le ((h z).trans (bound B z z)),l,
      (a l).trans_lt (u.trans_le (bound B l l))⟩
  intro z
  obtain ⟨B,s⟩ := q z
  exact ⟨B,fun l => ((bound B z l).trans (s l)).trans_eq (a z)⟩

lemma lowerPair (v : Profile m) (j : Fin 3) (x : repeated (MannaUnify.clip v) j) :
    repeated v j := by
  obtain ⟨a,b,ab,n,e⟩ := x
  have uncut (r : Fin m) (ne : MannaUnify.clip v j r ≠ 0) : MannaUnify.clip v j r = v j r := by
    unfold MannaUnify.clip at *
    split
    · rfl
    · rename_i h
      rw [if_neg h] at ne
      exact max_eq_left (le_of_not_gt fun p => ne (max_eq_right p.le))
  have bn : MannaUnify.clip v j b ≠ 0 := by
    intro zero
    rw [zero,abs_zero] at e
    exact (n j).ne (abs_eq_zero.mp e)
  exact ⟨a,b,ab,fun l => (MannaUnify.clip_point_le v l a).trans_lt (n l),
    by rw [← uncut a (n j).ne,← uncut b bn,e]⟩

end MannaPrices
open MannaPrices MannaBoundary MannaLink MixedManna

theorem mixed_manna_repeated_magnitude_alternative (m : ℕ) (v : Fin 3 → Fin m → ℝ) :
    (∃ A, fair v A ∧ efficient v A) ∨ twice v ∨ ∀ j, repeated v j := by
  by_cases n : ∃ A, fair (MannaUnify.clip v) A ∧ efficient (MannaUnify.clip v) A
  · obtain ⟨A,f,p⟩ := n
    exact .inl ⟨A,MannaUnify.lower v A f p⟩
  right
  by_cases x : twice (MannaUnify.clip v)
  · exact .inl (lowerTwice v x)
  exact .inr fun j => lowerPair v j (common (MannaUnify.clip_sign v) n x j)
