import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneAdjacentDominatingPairHasAtMostTwoUnitsOfDensityDeficit
import AFTD.Kb.Tcs.TwoImmuneAdjacentDominatingPairHasAtMostFourUnitsOfDensityDeficit
import AFTD.Kb.Tcs.TwoImmuneAdjacentDominatingPairSharpBoundInThreeResidueClasses
import AFTD.Kb.Tcs.TwoRootBalancedSplitFollowsFromTheExplicitIncidenceCertificateLibrary
import AFTD.Kb.Tcs.TwoRootBalancedSplitFollowsFromTheSixteenReducedOrders
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.CheckedIntegerCutBoxesCertifyTwoRootIncidenceColorings
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices
import AFTD.Kb.Tcs.CheapLockedTwoRootLayerRealizesValidFiniteIncidenceData
import AFTD.Kb.Tcs.TwoRootBalancedSplitFollowsFromEnumeratedCubicIncidenceData
import AFTD.Kb.Tcs.CheapTwoRootDominatedGraphReducesToSixteenOrdersOrExactAttachment
import AFTD.Kb.Tcs.ValidTwoRootIncidenceDataSatisfyTheEnumeratedIntegerEquations
import AFTD.Kb.Tcs.CheapLockedTwoRootLayerHasEnumeratedOwnerProfile
import AFTD.Kb.Tcs.CubicNeighborMultiplicityBoundsCertifyCutsWithPrescribedLoads

/-!
# two_root_balanced_split_from_four_filtered_orders

Topic: graphs   Node: 6622d015b6bd

Provenance: helper lemma. OP-2092, Question 1 in arXiv:2611.26556. Reuses the two-root incidence certificates of the earlier campaign IN-1431 and a new necessary condition on the partner of an owner with row code zero.

The balanced two-root split at price below eight follows from checking only the remaining canonical incidence matrices at orders 9, 10, 16 and 17. Retain only profiles without row codes 3 or 11, and require every owner of code zero to have a direct owner neighbor of nonzero code with both a root-visible and a root-invisible cubic neighbor. Suppose every such remaining cell admits the required coloring for all its valid oriented incidence data. Then in any finite graph with two distinct nonadjacent roots dominating all noncubic exterior vertices, no 2-cut avoiding both roots and 7m < 15(n−2)+8, there is a 2-cut separating the roots with at most one crossing at each root.
-/

open scoped Classical
noncomputable section
namespace RootSieve2092
open Finset RootData2092 RootLayout2092 RootChildren2092 RootModel2092 RootGrid2092
open RootPair2092 RootFibers2092 ImmuneMixed2092 RootLift2092 RootLabel2092 RootEqualCases2092
variable {cs : List ℕ} {z : ℕ}

def light (i : Index cs) := J i = 1 ∧ D i = 1 ∧ L i = 2 ∧ B i = 1

lemma share (s : Data cs) (v : Valid s z) {u w : Index cs} (h : light u) (e : s.direct u w)
    (t : Finset (Core cs)) (p : 0 < s.mass t) (m : Sum.inr u ∈ t) : Sum.inr w ∈ t :=
  (v.triple t p).2.2.2 u m h.1 h.2.1 h.2.2.1 (by rw [h.2.2.2]; decide) w e

set_option maxHeartbeats 2000000 in
lemma light_pair (s : Data cs) (v : Valid s z) (u w : Index cs)
    (hu : light u) (hw : light w) (e : s.direct u w) : Good s := by
  classical
  let C : Finset (Core cs) := {.inr u,.inr w}
  let sel (t : Finset (Core cs)) := Sum.inr u ∈ t ∧ (hit (frameIx cs) t ↔ false=true)
  let red (t : Finset (Core cs)) := if sel t then s.mass t else 0
  let blue (t : Finset (Core cs)) := if sel t then 0 else s.mass t
  have iu : (Sum.inr u : Core cs) ∈ C := by simp [C]
  have iw : (Sum.inr w : Core cs) ∈ C := by simp [C]
  have blank (r : Bool) : (Sum.inl r : Core cs) ∉ C := by simp [C]
  have nr : ∑ t, red t = 1 := by
    have h := v.row_sums u false
    rw [hu.2.2.1, hu.2.2.2] at h
    exact h
  have back := direct_symm s v e
  have both (t) (p : 0 < s.mass t) (q : sel t) (i : Index cs) (m : Sum.inr i ∈ C) :
      Sum.inr i ∈ t := by
    rcases (show i=u ∨ i=w by simpa [C] using m) with rfl|rfl
    · exact q.1
    · exact share s v hu e t p q.1
  have inside (i j : Index cs) (ii : Sum.inr i∈C) (jj : Sum.inr j∈C) (h : light i)
      (ij : s.direct i j) :
      (opp (neighbors s (.inr i)) (C:Set _) (.inr i)).card +
      (∑ t, paid C red blue (.inr i) t) ≤ 2 := by
    have degree : (opp (neighbors s (.inr i)) (C:Set _) (.inr i)).card ≤ J i := by
      rw [← v.root_degree i,← Finset.card_map (f:=(Function.Embedding.inl : Bool ↪ Core cs))]
      apply Finset.card_le_card
      intro t m
      obtain ⟨mem,opp⟩ := (mem_opp ..).mp m
      have re := (Finset.mem_filter.mp mem).2
      cases t with
      | inl r => exact Finset.mem_map.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ r,re⟩,rfl⟩
      | inr k =>
        have eq := only_neighbor s v i j h.2.1 ij k re
        subst k; exact False.elim (opp ⟨fun _ => ii,fun _ => jj⟩)
    have res : (∑t,paid C red blue (.inr i) t) + ∑t,red t ≤ ∑t,incident s i t := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro t _
      by_cases st : sel t
      · by_cases pos : 0<s.mass t
        · simp [paid,ii,red,blue,incident,st,both t pos st i ii]
        · have zt : s.mass t=0 := by omega
          simp [paid,ii,red,blue,incident,st,zt]
      · by_cases m : Sum.inr i ∈ t <;> by_cases mix : GroupedCut2092.mixed t C <;>
          simp [paid,ii,red,blue,incident,st,m,mix]
    have tot := RootPair2092.total s v i (by rw [h.2.2.2, h.2.2.1]; decide)
    rw [tot,nr,h.2.2.1] at res
    rw [h.1] at degree
    omega
  refine ⟨C,red,blue,⟨_,iu⟩,blank true,?_,?_⟩
  · intro t _; by_cases m : sel t <;> simp [red,blue,m]
  intro i
  rw [show cap C i=2 by simp [cap,blank]]
  cases i with
  | inl r =>
    have sub : opp (neighbors s (.inl r)) (C:Set _) (.inl r)⊆C := by
      intro j m; have op := ((mem_opp ..).mp m).2
      by_contra nh; exact op (iff_of_false nh (blank r))
    have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    have cards : ({Sum.inr w} : Finset (Core cs)).card=1 := Finset.card_singleton _
    have zero : ∑t : Finset (Core cs),paid C red blue (.inl r) t=0 := by
      apply Finset.sum_eq_zero; intro t _
      by_cases mr : Sum.inl r∈t
      · have no : ¬sel t := by
          intro st
          have h : hit (frameIx cs) t := ⟨_, Finset.mem_inter.mpr ⟨mr,by cases r <;> simp [frameIx]⟩⟩
          exact Bool.false_ne_true (st.2.mp h)
        simp [paid,red,no,blank]
      · simp [paid,mr]
    rw [zero]; omega
  | inr i =>
    by_cases hi : i=u
    · subst i; exact inside u w iu iw hu e
    by_cases hw' : i=w
    · subst i; exact inside w u iw iu hw back
    have out : (Sum.inr i : Core cs)∉C := by simp [C,hi,hw']
    have zero : opp (neighbors s (.inr i)) (C:Set _) (.inr i)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j m; obtain ⟨mem,op⟩ := (mem_opp ..).mp m
      have jc : j∈C := by by_contra nj; exact op (iff_of_false nj out)
      have rel' := (Finset.mem_filter.mp mem).2
      rcases (show j=Sum.inr u ∨ j=Sum.inr w from by simpa [C] using jc) with rfl|rfl
      · exact hw' (only_neighbor s v u w hu.2.1 e i (direct_symm s v rel'))
      · exact hi (only_neighbor s v w u hw.2.1 back i (direct_symm s v rel'))
    have bound : ∑t : Finset (Core cs),paid C red blue (.inr i) t ≤ ∑t,red t := by
      apply Finset.sum_le_sum; intro t _; unfold paid; split <;> simp
    rw [zero,Finset.card_empty,zero_add]
    exact bound.trans (by omega)

def partner (k : ℕ) : Bool :=
  let r := (table[k]?).getD ⟨0,0,0,0,0,0⟩
  decide (k ≠ 0 ∧ 0 < r.direct ∧ 0 < r.seen ∧ r.seen < r.leaves)

lemma valid_partner (s : Data cs) (v : Valid s z) (p : Fin cs.length) (ep : cs.get p = 0)
    (no : ∀ q, s.links p q = true → partner (cs.get q) ≠ true) : Good s := by
  let u : Index cs := .owner p
  have hu : light u := by
    simp only [light,u,J,D,L,B,readRow,ep]
    decide
  have pos : 0 < (Finset.univ.filter (s.direct u)).card := by rw [v.direct_degree, hu.2.1]; decide
  obtain ⟨w,hw⟩ := Finset.card_pos.mp pos
  have e := (Finset.mem_filter.mp hw).2
  have hd : 0 < D w := by
    rw [← v.direct_degree]
    exact Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,direct_symm s v e⟩⟩
  have both (b : Bool) : 0 < (if b then B w else L w-B w) := by
    have h := v.row_sums u b
    have pos' : 0 < (if b then B u else L u-B u) := by rw [hu.2.2.1,hu.2.2.2]; cases b <;> decide
    rw [← h] at pos'
    rw [← v.row_sums w b]
    apply lt_of_lt_of_le pos'
    apply Finset.sum_le_sum; intro t _
    split
    · rename_i he
      by_cases p : 0 < s.mass t
      · rw [if_pos ⟨share s v hu e t p he.1,he.2⟩]
      · omega
    · exact Nat.zero_le _
  have hb : 0 < B w := both true
  have hl : B w < L w := Nat.sub_pos_iff_lt.mp (both false)
  apply light_pair s v u w hu _ e
  cases w with
  | owner q =>
    have hq : cs.get q = 0 := by
      by_contra nz
      apply no q e
      unfold partner
      exact decide_eq_true ⟨nz,hd,hb,hl⟩
    simp only [light,J,D,L,B,readRow,hq]
    decide
  | needy _ _ => exact False.elim (Nat.lt_irrefl 0 hb)
  | regular _ _ => exact False.elim (Nat.lt_irrefl 0 hb)

def discard (cs : List ℕ) : Bool :=
  cs.contains 3 || cs.contains 11 || (cs.contains 0 && !(cs.any partner))

lemma discard_ok (h : discard cs = true) : ProfileOK cs z := by
  simp only [discard, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_iff_mem] at h
  intro s v
  rcases h with (three | eleven) | ⟨zero,no⟩
  · obtain ⟨p, ep⟩ := List.mem_iff_get.mp three
    apply RootPair2092.needy_pair s v p ⟨0,by simp only [N,readRow,ep]; decide⟩ <;>
      simp only [J,D,L,B,readRow,ep] <;> decide
  · obtain ⟨p, ep⟩ := List.mem_iff_get.mp eleven
    apply RootPair2092.needy_pair s v p ⟨0,by simp only [N,readRow,ep]; decide⟩ <;>
      simp only [J,D,L,B,readRow,ep] <;> decide
  obtain ⟨p, ep⟩ := List.mem_iff_get.mp zero
  apply valid_partner s v p ep
  intro q _ h
  have somePartner := List.any_eq_true.mpr (show ∃ k∈cs, partner k=true from ⟨cs.get q,List.get_mem cs q,h⟩)
  simp [no] at somePartner

open RootEnum2092 RootAtlas2092 RootDynamic2092 RootTickets2092

def possible (cs rows : List ℕ) : Bool :=
  (List.finRange cs.length).all fun i => cs.get i != 0 ||
    (List.finRange cs.length).any fun j => matrix rows i j && partner (cs.get j)

lemma possible_of_failure (s : Data cs) (v : Valid s z) (h : ¬Good s) {rows : List ℕ}
    (he : s.links = matrix rows) : possible cs rows = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply Bool.or_eq_true_iff.mpr
  by_cases hi : cs.get i = 0
  · right
    by_contra bad
    apply h
    apply valid_partner s v i hi
    intro j e good
    apply bad
    rw [he] at e
    exact List.any_eq_true.mpr ⟨j,List.mem_finRange j,Bool.and_eq_true_iff.mpr ⟨e,good⟩⟩
  · left; simpa using hi

def outstanding (n : ℕ) : List Cell :=
  ((candidates n).filter fun q => !(discard q.1)).flatMap fun q =>
    ((walk q.1 q.1.length []).filter (possible q.1)).map fun rows => ⟨q.1,q.2,rows⟩

theorem filtered {n : ℕ} (h : ∀ c ∈ outstanding n, OrientedCell c)
    (mem : (cs,z) ∈ candidates n) : ProfileOK cs z := by
  by_cases d : discard cs=true
  · exact discard_ok d
  apply RootSelected2092.from_walk
  intro rows hr s he v left
  by_contra bad
  have ok : possible cs rows=true := possible_of_failure s v bad he
  have inc : (⟨cs,z,rows⟩:Cell) ∈ outstanding n := by
    apply List.mem_flatMap.mpr
    refine ⟨(cs,z),List.mem_filter.mpr ⟨mem, by simpa using d⟩,?_⟩
    exact List.mem_map.mpr ⟨rows,List.mem_filter.mpr ⟨hr,ok⟩,rfl⟩
  exact bad (h _ inc s he v left)
end RootSieve2092
end
section
set_option linter.unusedVariables false

namespace RootWindowCases2092.E23P272G0
open RootWindow2092 RootAtlas2092 RootBox2092 RootFlat2092 RootCount2092 RootDynamic2092
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
def cell : Cell := ⟨[10,10,22],0,[0,0,0]⟩
def view : RootFlat2092.View := ⟨0,1,[0,1,2,3,4,5,6,7,8],[⟨0,true,false,[(2,(.choice 0 1)),(3,(.choice 1 1)),(4,(.choice 2 1)),(5,(.choice 3 1)),(6,(.choice 4 1)),(7,(.choice 5 1)),(8,(.choice 6 1)),(9,(.choice 7 1)),(10,(.choice 8 1))],[(0,.never),(1,.never)],[]⟩,⟨1,true,false,[(2,(.choice 0 0)),(3,(.choice 1 0)),(4,(.choice 2 0)),(5,(.choice 3 0)),(6,(.choice 4 0)),(7,(.choice 5 0)),(8,(.choice 6 0)),(9,(.choice 7 0)),(10,(.choice 8 0))],[(0,.never),(1,.never)],[]⟩,⟨2,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never),(8,.never),(9,.never),(10,.never)],[(0,(.choice 0 1)),(1,(.choice 0 0))],[0,1,2,3,4,5,6,7,8,9]⟩,⟨3,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never),(8,.never),(9,.never),(10,.never)],[(0,(.choice 1 1)),(1,(.choice 1 0))],[0,1,2,3,4,10,11,12,13,14]⟩,⟨4,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never),(8,.never),(9,.always),(10,.never)],[(0,(.choice 2 1)),(1,(.choice 2 0))],[0,5,6,7,8,10,11,12,13,15]⟩,⟨5,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never),(8,.never),(9,.never),(10,.never)],[(0,(.choice 3 1)),(1,(.choice 3 0))],[1,5,9]⟩,⟨6,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never),(8,.never),(9,.never),(10,.never)],[(0,(.choice 4 1)),(1,(.choice 4 0))],[2,6,9]⟩,⟨7,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never),(8,.never),(9,.never),(10,.never)],[(0,(.choice 5 1)),(1,(.choice 5 0))],[3,10,14]⟩,⟨8,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never),(8,.never),(9,.never),(10,.never)],[(0,(.choice 6 1)),(1,(.choice 6 0))],[4,11,14]⟩,⟨9,false,true,[(2,.never),(3,.never),(4,.always),(5,.never),(6,.never),(7,.never),(8,.never),(9,.never),(10,.never)],[(0,(.choice 7 1)),(1,(.choice 7 0))],[7,12,15]⟩,⟨10,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never),(8,.never),(9,.never),(10,.never)],[(0,(.choice 8 1)),(1,(.choice 8 0))],[8,13,15]⟩],[(.leaf 0 0 4),(.leaf 1 1 4),(.leaf 2 2 4),(.leaf 3 3 4),(.leaf 4 4 4),(.leaf 5 5 4),(.leaf 6 6 4),(.leaf 7 7 2),(.leaf 8 8 4),(.leaf 9 9 4),(.leaf 10 10 4),(.leaf 11 11 4),(.leaf 12 12 2),(.leaf 13 13 4),(.leaf 14 14 4),(.leaf 15 15 2),(.switch 16 0),(.switch 17 1),(.switch 18 2),(.switch 19 3),(.switch 20 4),(.switch 21 5),(.switch 22 6),(.switch 23 7),(.switch 24 8)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],#[4,4,4,4,4,4,4,2,4,4,4,4,2,4,4,2,1,1,1,1,1,1,1,1,1],#[⟨[],0⟩,⟨[0,1,2,3,4,5,6,7,8,9],5⟩,⟨[],0⟩,⟨[0,1,2,3,4,10,11,12,13,14],5⟩,⟨[],0⟩,⟨[0,5,6,7,8,10,11,12,13,15],4⟩,⟨[],0⟩,⟨[1,5,9],4⟩,⟨[],0⟩,⟨[2,6,9],4⟩,⟨[],0⟩,⟨[3,10,14],4⟩,⟨[],0⟩,⟨[4,11,14],4⟩,⟨[],0⟩,⟨[7,12,15],2⟩,⟨[],0⟩,⟨[8,13,15],4⟩,⟨[],0⟩]⟩
def cuts : Array Box := #[⟨100,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0],#[2,1,1,1,3,3,3,3,3]⟩,⟨100,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0],#[2,1,1,2,1,3,3,3,3]⟩,⟨101,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0],#[2,1,1,2,2,1,1,1,3]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,1,1,2,2,1,1,2,3]⟩,⟨101,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0],#[2,1,1,2,2,1,2,1,1]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,1,1,2,2,1,2,1,2]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,1,1,2,2,1,2,2,3]⟩,⟨101,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0],#[2,1,1,2,2,2,1,1,1]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,1,1,2,2,2,1,1,2]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,1,1,2,2,2,1,2,3]⟩,⟨493,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,4,0,0,0,0,4,0],#[2,1,1,2,2,2,2,1,3]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,1,1,2,2,2,2,2,3]⟩,⟨100,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0],#[2,1,2,1,3,3,3,3,3]⟩,⟨100,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0],#[2,1,2,2,1,3,3,3,3]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,1,2,2,2,1,1,1,3]⟩,⟨1653,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,1,4,0,0,0,0,0,2],#[2,1,2,2,2,1,1,2,3]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,1,2,2,2,1,2,1,3]⟩,⟨1653,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,1,4,0,0,0,0,0,2],#[2,1,2,2,2,1,2,2,3]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,1,2,2,2,2,1,1,3]⟩,⟨1653,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,1,4,0,0,0,0,0,2],#[2,1,2,2,2,2,1,2,3]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,1,2,2,2,2,2,1,3]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,1,2,2,2,2,2,2,1]⟩,⟨2045,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[2,1,2,2,2,2,2,2,2]⟩,⟨100,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0],#[2,2,1,1,3,3,3,3,3]⟩,⟨100,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0],#[2,2,1,2,1,3,3,3,3]⟩,⟨101,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0],#[2,2,1,2,2,1,1,1,1]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,2,1,2,2,1,1,1,2]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,2,1,2,2,1,1,2,3]⟩,⟨493,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,4,0,0,0,0,4,0],#[2,2,1,2,2,1,2,1,3]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,2,1,2,2,1,2,2,3]⟩,⟨493,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,4,0,0,0,0,4,0],#[2,2,1,2,2,2,1,1,3]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,2,1,2,2,2,1,2,3]⟩,⟨493,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,4,0,0,0,0,4,0],#[2,2,1,2,2,2,2,1,3]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,2,1,2,2,2,2,2,3]⟩,⟨100,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0],#[2,2,2,1,3,3,3,3,3]⟩,⟨100,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0],#[2,2,2,2,1,3,3,3,3]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,2,2,2,2,1,1,1,3]⟩,⟨1653,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,1,4,0,0,0,0,0,2],#[2,2,2,2,2,1,1,2,3]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,2,2,2,2,1,2,1,3]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,2,2,2,2,1,2,2,1]⟩,⟨2045,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[2,2,2,2,2,1,2,2,2]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,2,2,2,2,2,1,1,3]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,2,2,2,2,2,1,2,1]⟩,⟨2045,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[2,2,2,2,2,2,1,2,2]⟩,⟨1552,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2],#[2,2,2,2,2,2,2,1,3]⟩,⟨2045,#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[0,0,0,0,0,0,0,0,1,4,0,0,0,1,4,2],#[2,2,2,2,2,2,2,2,3]⟩]
def sys := numeric view cuts
def data0 : Window := #[(0,0),(0,2),(0,2),(1,2),(1,2),(0,0),(0,0),(0,0),(0,0),(2,4),(0,0),(0,0),(0,0),(2,2),(2,3),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data1 : Reasons := #[(none,none),(none,none),(none,none),((some 11),none),((some 13),none),(none,none),(none,none),(none,none),(none,none),((some 7),none),(none,none),(none,none),(none,none),(none,none),((some 11),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data2 : Window := #[(0,0),(0,2),(0,2),(0,2),(0,2),(0,0),(0,0),(0,0),(0,0),(1,4),(0,0),(0,0),(0,0),(2,2),(1,3),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data3 : Reasons := #[(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,(some 5)),(none,(some 5)),(none,none),(none,none),(none,none),(none,(some 5)),(none,(some 5)),(none,none),(none,none),(none,(some 3)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data4 : Window := #[(0,1),(0,2),(0,2),(0,2),(0,2),(0,1),(0,1),(0,0),(0,0),(1,4),(0,1),(0,1),(0,0),(2,2),(1,4),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data5 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 17),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data6 : Tree := (.tighten data4 data5 (.tighten data2 data3 (.tighten data0 data1 (.empty 3))))
def data7 : Window := #[(0,0),(1,1),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(2,2),(0,0),(0,0),(0,0),(1,1),(2,2),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data8 : Reasons := #[(none,none),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,none),(none,none),(none,none),(none,none),(none,(some 1)),(none,none),(none,none),(none,none),(none,none),(none,(some 3)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data9 : Window := #[(0,0),(1,2),(1,2),(0,2),(0,2),(0,0),(0,0),(0,0),(1,1),(2,3),(0,0),(0,0),(0,0),(1,1),(2,4),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data10 : Reasons := #[(none,none),((some 7),none),((some 9),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data11 : Tree := (.tighten data9 data10 (.tighten data7 data8 (.empty 7)))
def data12 : Tree := (.box 0)
def data13 : Tree := (.box 1)
def data14 : Tree := (.box 2)
def data15 : Tree := (.box 3)
def data16 : Tree := (.branch 23 0 data14 data15)
def data17 : Tree := (.box 4)
def data18 : Tree := (.box 5)
def data19 : Tree := (.branch 24 0 data17 data18)
def data20 : Tree := (.box 6)
def data21 : Tree := (.branch 23 0 data19 data20)
def data22 : Tree := (.branch 22 0 data16 data21)
def data23 : Tree := (.box 7)
def data24 : Tree := (.box 8)
def data25 : Tree := (.branch 24 0 data23 data24)
def data26 : Tree := (.box 9)
def data27 : Tree := (.branch 23 0 data25 data26)
def data28 : Tree := (.box 10)
def data29 : Tree := (.box 11)
def data30 : Tree := (.branch 23 0 data28 data29)
def data31 : Tree := (.branch 22 0 data27 data30)
def data32 : Tree := (.branch 21 0 data22 data31)
def data33 : Tree := (.branch 20 0 data13 data32)
def data34 : Tree := (.branch 19 0 data12 data33)
def data35 : Tree := (.box 12)
def data36 : Tree := (.box 13)
def data37 : Tree := (.box 14)
def data38 : Tree := (.box 15)
def data39 : Tree := (.branch 23 0 data37 data38)
def data40 : Tree := (.box 16)
def data41 : Tree := (.box 17)
def data42 : Tree := (.branch 23 0 data40 data41)
def data43 : Tree := (.branch 22 0 data39 data42)
def data44 : Tree := (.box 18)
def data45 : Tree := (.box 19)
def data46 : Tree := (.branch 23 0 data44 data45)
def data47 : Tree := (.box 20)
def data48 : Tree := (.box 21)
def data49 : Tree := (.box 22)
def data50 : Tree := (.branch 24 0 data48 data49)
def data51 : Tree := (.branch 23 0 data47 data50)
def data52 : Tree := (.branch 22 0 data46 data51)
def data53 : Tree := (.branch 21 0 data43 data52)
def data54 : Tree := (.branch 20 0 data36 data53)
def data55 : Tree := (.branch 19 0 data35 data54)
def data56 : Tree := (.branch 18 0 data34 data55)
def data57 : Tree := (.box 23)
def data58 : Tree := (.box 24)
def data59 : Tree := (.box 25)
def data60 : Tree := (.box 26)
def data61 : Tree := (.branch 24 0 data59 data60)
def data62 : Tree := (.box 27)
def data63 : Tree := (.branch 23 0 data61 data62)
def data64 : Tree := (.box 28)
def data65 : Tree := (.box 29)
def data66 : Tree := (.branch 23 0 data64 data65)
def data67 : Tree := (.branch 22 0 data63 data66)
def data68 : Tree := (.box 30)
def data69 : Tree := (.box 31)
def data70 : Tree := (.branch 23 0 data68 data69)
def data71 : Tree := (.box 32)
def data72 : Tree := (.box 33)
def data73 : Tree := (.branch 23 0 data71 data72)
def data74 : Tree := (.branch 22 0 data70 data73)
def data75 : Tree := (.branch 21 0 data67 data74)
def data76 : Tree := (.branch 20 0 data58 data75)
def data77 : Tree := (.branch 19 0 data57 data76)
def data78 : Tree := (.box 34)
def data79 : Tree := (.box 35)
def data80 : Tree := (.box 36)
def data81 : Tree := (.box 37)
def data82 : Tree := (.branch 23 0 data80 data81)
def data83 : Tree := (.box 38)
def data84 : Tree := (.box 39)
def data85 : Tree := (.box 40)
def data86 : Tree := (.branch 24 0 data84 data85)
def data87 : Tree := (.branch 23 0 data83 data86)
def data88 : Tree := (.branch 22 0 data82 data87)
def data89 : Tree := (.box 41)
def data90 : Tree := (.box 42)
def data91 : Tree := (.box 43)
def data92 : Tree := (.branch 24 0 data90 data91)
def data93 : Tree := (.branch 23 0 data89 data92)
def data94 : Tree := (.box 44)
def data95 : Tree := (.box 45)
def data96 : Tree := (.branch 23 0 data94 data95)
def data97 : Tree := (.branch 22 0 data93 data96)
def data98 : Tree := (.branch 21 0 data88 data97)
def data99 : Tree := (.branch 20 0 data79 data98)
def data100 : Tree := (.branch 19 0 data78 data99)
def data101 : Tree := (.branch 18 0 data77 data100)
def data102 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(4,4),(0,0),(0,0),(0,0),(1,1),(4,4),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data103 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 3),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data104 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(4,4),(0,0),(0,0),(0,0),(1,1),(2,4),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data105 : Reasons := #[(none,none),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data106 : Tree := (.tighten data104 data105 (.tighten data102 data103 (.branch 17 0 data56 data101)))
def data107 : Window := #[(0,0),(0,2),(0,2),(0,2),(0,2),(0,0),(0,0),(0,0),(1,1),(2,4),(0,0),(0,0),(0,0),(1,1),(2,4),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data108 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 7),none),(none,none),(none,none),(none,none),(none,none),((some 11),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data109 : Window := #[(0,0),(0,2),(0,2),(0,2),(0,2),(0,0),(0,0),(0,0),(1,1),(1,4),(0,0),(0,0),(0,0),(1,1),(1,4),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data110 : Reasons := #[(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,(some 5)),(none,(some 5)),(none,none),(none,none),(none,none),(none,(some 5)),(none,(some 5)),(none,none),(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data111 : Tree := (.tighten data109 data110 (.tighten data107 data108 (.branch 9 3 data11 data106)))
def data112 : Window := #[(0,1),(0,2),(0,2),(0,2),(0,2),(0,1),(0,1),(0,0),(0,1),(1,4),(0,1),(0,1),(0,0),(1,2),(1,4),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data113 : Reasons := #[(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data114 : Window := #[(0,2),(0,2),(0,2),(0,2),(0,2),(0,1),(0,2),(0,0),(0,1),(1,4),(0,1),(0,2),(0,0),(1,2),(1,4),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data115 : Tree := (.tighten data114 data5 (.tighten data112 data113 (.branch 8 0 data6 data111)))
def data116 : Window := #[(0,0),(1,2),(1,2),(0,2),(0,2),(0,0),(0,0),(0,0),(2,2),(2,3),(0,0),(0,0),(0,0),(0,0),(2,4),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data117 : Reasons := #[(none,none),((some 7),none),((some 9),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 7),none),(none,none),(none,none),(none,none),(none,none),((some 11),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data118 : Window := #[(0,0),(0,2),(0,2),(0,2),(0,2),(0,0),(0,0),(0,0),(2,2),(1,3),(0,0),(0,0),(0,0),(0,0),(1,4),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data119 : Reasons := #[(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,(some 5)),(none,(some 5)),(none,none),(none,none),(none,(some 1)),(none,(some 5)),(none,(some 5)),(none,none),(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data120 : Tree := (.tighten data118 data119 (.tighten data116 data117 (.empty 1)))
def data121 : Window := #[(0,2),(0,2),(0,2),(0,2),(0,2),(0,1),(0,2),(0,0),(0,2),(1,4),(0,1),(0,2),(0,0),(0,2),(1,4),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data122 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 15),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data123 : Tree := (.tighten data121 data122 (.branch 8 1 data115 data120))
def data124 : Window := #[(0,0),(0,2),(0,2),(0,2),(0,2),(0,0),(0,0),(0,0),(1,1),(1,4),(0,0),(0,0),(1,1),(1,1),(1,3),(1,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data125 : Reasons := #[(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,(some 5)),(none,(some 5)),(none,none),(none,(some 5)),(none,none),(none,(some 5)),(none,(some 5)),(none,none),(none,(some 5)),(none,(some 3)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data126 : Window := #[(0,2),(0,2),(0,2),(0,2),(0,2),(0,1),(0,2),(0,0),(1,2),(1,4),(0,1),(0,2),(1,1),(1,2),(1,4),(1,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data127 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 17),none),(none,none),(none,none),(none,none),(none,none),((some 17),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data128 : Window := #[(0,2),(0,2),(0,2),(0,2),(0,2),(0,1),(0,2),(0,0),(0,2),(1,4),(0,1),(0,2),(1,1),(0,2),(1,4),(1,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data129 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 15)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data130 : Tree := (.tighten data128 data129 (.tighten data126 data127 (.tighten data124 data125 (.empty 17))))
def data131 : Window := #[(0,2),(0,2),(0,2),(0,2),(0,2),(0,1),(0,2),(0,0),(0,2),(1,4),(0,1),(0,2),(0,1),(0,2),(1,4),(1,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data132 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 11),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data133 : Tree := (.tighten data131 data132 (.branch 12 0 data123 data130))
def data134 : Window := #[(0,1),(0,2),(0,2),(0,2),(1,2),(0,1),(0,1),(0,0),(1,1),(1,4),(2,2),(0,1),(0,1),(1,1),(1,2),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data135 : Reasons := #[(none,none),(none,none),(none,none),(none,none),((some 13),none),(none,none),(none,none),(none,none),((some 17),none),(none,none),(none,none),(none,none),(none,none),((some 17),none),((some 13),none),((some 17),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data136 : Window := #[(0,1),(0,2),(0,2),(0,2),(0,2),(0,1),(0,1),(0,0),(0,1),(1,4),(2,2),(0,1),(0,1),(0,1),(0,2),(1,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data137 : Reasons := #[(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 5)),(none,none),(none,(some 5)),(none,none),(none,none),(none,(some 5)),(none,none),(none,(some 5)),(none,(some 11)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data138 : Tree := (.tighten data136 data137 (.tighten data134 data135 (.empty 5)))
def data139 : Window := #[(0,2),(0,2),(0,2),(0,2),(0,2),(0,1),(0,2),(0,0),(0,2),(1,4),(0,2),(0,2),(0,1),(0,2),(0,4),(1,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data140 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 7),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data141 : Tree := (.tighten data139 data140 (.branch 10 1 data133 data138))
def data142 : Window := #[(0,1),(0,2),(1,2),(0,2),(0,2),(2,2),(0,1),(0,0),(1,1),(1,2),(0,1),(0,1),(0,1),(1,1),(1,4),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data143 : Reasons := #[(none,none),(none,none),((some 9),none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 17),none),((some 9),none),(none,none),(none,none),(none,none),((some 17),none),((some 11),none),((some 17),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data144 : Window := #[(0,1),(0,2),(0,2),(0,2),(0,2),(2,2),(0,1),(0,0),(0,1),(0,2),(0,1),(0,1),(0,1),(0,1),(0,4),(1,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data145 : Reasons := #[(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 5)),(none,none),(none,(some 5)),(none,(some 7)),(none,(some 5)),(none,(some 5)),(none,none),(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data146 : Tree := (.tighten data144 data145 (.tighten data142 data143 (.empty 5)))
def data147 : Window := #[(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,0),(0,2),(0,4),(0,2),(0,2),(0,1),(0,2),(0,4),(1,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data148 : Tree := (.tighten data147 data122 (.branch 5 1 data141 data146))
def data149 : Window := #[(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(2,2),(0,1),(0,1),(0,1),(1,2),(1,3),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data150 : Reasons := #[(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,none),(none,(some 1)),(none,none),(none,(some 1)),(none,(some 1)),(none,none),(none,none),(none,none),(none,none),(none,(some 3)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data151 : Window := #[(0,1),(1,2),(0,2),(0,2),(0,2),(0,0),(0,1),(1,1),(1,2),(2,3),(0,1),(0,1),(0,1),(1,2),(1,4),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data152 : Reasons := #[(none,none),((some 7),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 7),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data153 : Tree := (.tighten data151 data152 (.tighten data149 data150 (.empty 7)))
def data154 : Window := #[(0,0),(0,1),(0,1),(0,1),(0,1),(1,1),(0,0),(1,1),(1,1),(1,2),(0,0),(0,0),(0,0),(1,1),(1,4),(0,0),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data155 : Reasons := #[(none,(some 5)),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,none),(none,(some 5)),(none,none),(none,(some 5)),(none,(some 1)),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,none),(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data156 : Tree := (.tighten data154 data155 (.empty 9))
def data157 : Window := #[(0,1),(0,2),(0,2),(0,2),(0,2),(0,1),(0,1),(1,1),(1,2),(1,3),(0,1),(0,1),(0,1),(1,2),(1,4),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data158 : Window := #[(0,1),(0,2),(0,2),(0,2),(0,2),(0,1),(0,1),(1,1),(1,2),(0,3),(0,1),(0,1),(0,1),(1,2),(0,4),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data159 : Reasons := #[(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,(some 5)),(none,(some 5)),(none,none),(none,none),(none,(some 1)),(none,(some 5)),(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data160 : Window := #[(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(1,1),(1,2),(0,4),(0,2),(0,2),(0,1),(1,2),(0,4),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data161 : Window := #[(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(1,1),(0,2),(0,4),(0,2),(0,2),(0,1),(0,2),(0,4),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data162 : Tree := (.tighten data161 data129 (.tighten data160 data127 (.tighten data158 data159 (.tighten data157 data108 (.branch 5 0 data153 data156)))))
def data163 : Tree := (.branch 7 0 data148 data162)
def data164 : Window := #[(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,0),(2,2),(0,4),(0,2),(0,2),(2,2),(2,2),(0,3),(0,0),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data165 : Window := #[(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,0),(0,2),(0,4),(0,2),(0,2),(2,2),(0,2),(0,3),(0,0),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data166 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 15)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 3)),(none,(some 15)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data167 : Tree := (.tighten data165 data166 (.tighten data164 data127 (.empty 5)))
def data168 : Tree := (.branch 12 1 data163 data167)
def data169 : Window := #[(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(2,2),(2,2),(0,3),(0,2),(0,2),(0,0),(2,2),(0,4),(0,0),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data170 : Window := #[(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(2,2),(0,2),(0,3),(0,2),(0,2),(0,0),(0,2),(0,4),(0,0),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data171 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 1)),(none,none),(none,none),(none,(some 15)),(none,none),(none,none),(none,(some 15)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data172 : Tree := (.tighten data170 data171 (.tighten data169 data127 (.empty 5)))
def data173 : Tree := (.branch 7 1 data168 data172)
def data174 : Window := #[(0,1),(0,2),(0,2),(1,2),(1,2),(0,1),(0,1),(0,1),(0,1),(1,4),(0,1),(0,1),(0,1),(3,4),(1,2),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data175 : Window := #[(0,1),(0,2),(0,2),(0,2),(0,2),(0,1),(0,1),(0,1),(0,1),(0,4),(0,1),(0,1),(0,1),(3,4),(0,2),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data176 : Reasons := #[(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,none),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,none),(none,(some 3)),(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data177 : Tree := (.tighten data175 data176 (.tighten data174 data1 (.empty 3)))
def data178 : Tree := (.branch 13 2 data173 data177)
def data179 : Window := #[(0,1),(0,2),(0,2),(0,2),(0,1),(0,1),(0,1),(0,1),(0,1),(0,4),(0,1),(3,4),(0,1),(0,1),(0,1),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data180 : Reasons := #[(none,(some 5)),(none,none),(none,none),(none,none),(none,(some 13)),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,none),(none,(some 5)),(none,none),(none,(some 5)),(none,(some 5)),(none,(some 13)),(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data181 : Tree := (.tighten data179 data180 (.empty 17))
def data182 : Tree := (.branch 11 2 data178 data181)
def data183 : Window := #[(0,1),(0,2),(0,2),(0,1),(0,2),(0,1),(0,1),(0,1),(0,1),(0,4),(3,4),(0,1),(0,1),(0,1),(0,1),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data184 : Reasons := #[(none,(some 5)),(none,none),(none,none),(none,(some 11)),(none,none),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,none),(none,none),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,(some 11)),(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data185 : Tree := (.tighten data183 data184 (.empty 17))
def data186 : Tree := (.branch 10 2 data182 data185)
def data187 : Window := #[(0,1),(1,2),(1,2),(0,2),(0,2),(0,1),(0,1),(0,1),(3,4),(1,2),(0,1),(0,1),(0,1),(0,1),(1,4),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data188 : Window := #[(0,1),(0,2),(0,2),(0,2),(0,2),(0,1),(0,1),(0,1),(3,4),(0,2),(0,1),(0,1),(0,1),(0,1),(0,4),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data189 : Reasons := #[(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,none),(none,(some 1)),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,none),(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data190 : Tree := (.tighten data188 data189 (.tighten data187 data117 (.empty 1)))
def data191 : Tree := (.branch 8 2 data186 data190)
def data192 : Window := #[(0,1),(0,2),(0,1),(0,2),(0,2),(0,1),(3,4),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,4),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data193 : Reasons := #[(none,(some 5)),(none,none),(none,(some 9)),(none,none),(none,none),(none,(some 5)),(none,none),(none,(some 5)),(none,(some 5)),(none,(some 9)),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,none),(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data194 : Tree := (.tighten data192 data193 (.empty 17))
def data195 : Tree := (.branch 6 2 data191 data194)
def data196 : Window := #[(0,1),(0,1),(0,2),(0,2),(0,2),(3,4),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,4),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data197 : Reasons := #[(none,(some 5)),(none,(some 7)),(none,none),(none,none),(none,none),(none,none),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,(some 7)),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,none),(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data198 : Tree := (.tighten data196 data197 (.empty 17))
def data199 : Tree := (.branch 5 2 data195 data198)
def data200 : Window := #[(0,0),(0,0),(0,0),(1,1),(3,3),(0,1),(0,1),(0,1),(0,1),(0,1),(1,1),(0,0),(0,0),(0,0),(0,0),(0,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data201 : Reasons := #[(none,(some 3)),(none,(some 3)),(none,(some 3)),(none,(some 3)),(none,(some 3)),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 3)),(none,(some 3)),(none,(some 3)),(none,(some 3)),(none,(some 3)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data202 : Window := #[(0,2),(0,2),(0,2),(1,2),(3,4),(0,2),(0,2),(0,2),(0,2),(0,2),(1,2),(0,1),(0,2),(0,2),(0,1),(0,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data203 : Reasons := #[(none,none),(none,none),(none,none),((some 11),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 11),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data204 : Window := #[(0,2),(0,2),(0,2),(0,2),(3,4),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,1),(0,2),(0,2),(0,1),(0,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data205 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 1)),(none,(some 1)),(none,none),(none,(some 1)),(none,(some 1)),(none,(some 3)),(none,(some 13)),(none,none),(none,(some 3)),(none,(some 13)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data206 : Tree := (.tighten data204 data205 (.tighten data202 data203 (.tighten data200 data201 (.empty 7))))
def data207 : Tree := (.branch 4 2 data199 data206)
def data208 : Window := #[(0,0),(0,0),(0,0),(3,3),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,0),(1,1),(0,0),(0,0),(0,0),(0,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data209 : Window := #[(0,2),(0,2),(0,2),(3,4),(1,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,1),(1,2),(0,2),(0,2),(0,1),(0,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data210 : Reasons := #[(none,none),(none,none),(none,none),(none,none),((some 13),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 13),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data211 : Window := #[(0,2),(0,2),(0,2),(3,4),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,1),(0,2),(0,2),(0,2),(0,1),(0,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data212 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,none),(none,(some 1)),(none,(some 1)),(none,(some 11)),(none,(some 3)),(none,none),(none,(some 3)),(none,(some 11)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data213 : Tree := (.tighten data211 data212 (.tighten data209 data210 (.tighten data208 data201 (.empty 7))))
def data214 : Tree := (.branch 3 2 data207 data213)
def data215 : Window := #[(0,0),(1,1),(3,3),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(0,1),(0,1),(0,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data216 : Reasons := #[(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 3)),(none,(some 3)),(none,(some 3)),(none,(some 3)),(none,(some 3)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data217 : Window := #[(0,2),(1,2),(3,4),(0,2),(0,2),(1,2),(0,1),(0,2),(0,2),(0,1),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data218 : Reasons := #[(none,none),((some 7),none),(none,none),(none,none),(none,none),((some 7),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data219 : Window := #[(0,2),(0,2),(3,4),(0,2),(0,2),(0,2),(0,1),(0,2),(0,2),(0,1),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data220 : Reasons := #[(none,none),(none,none),(none,none),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 9)),(none,none),(none,(some 1)),(none,(some 9)),(none,(some 3)),(none,(some 3)),(none,none),(none,(some 3)),(none,(some 3)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data221 : Tree := (.tighten data219 data220 (.tighten data217 data218 (.tighten data215 data216 (.empty 7))))
def data222 : Tree := (.branch 2 2 data214 data221)
def data223 : Window := #[(0,0),(3,3),(1,1),(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(0,1),(0,1),(0,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data224 : Window := #[(0,2),(3,4),(1,2),(0,2),(0,2),(0,1),(1,2),(0,2),(0,2),(0,1),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data225 : Reasons := #[(none,none),(none,none),((some 9),none),(none,none),(none,none),(none,none),((some 9),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data226 : Window := #[(0,2),(3,4),(0,2),(0,2),(0,2),(0,1),(0,2),(0,2),(0,2),(0,1),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data227 : Reasons := #[(none,none),(none,none),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 7)),(none,(some 1)),(none,none),(none,(some 1)),(none,(some 7)),(none,(some 3)),(none,(some 3)),(none,none),(none,(some 3)),(none,(some 3)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data228 : Tree := (.tighten data226 data227 (.tighten data224 data225 (.tighten data223 data216 (.empty 7))))
def data229 : Tree := (.branch 1 2 data222 data228)
def data230 : Window := #[(3,4),(0,2),(0,2),(0,2),(0,2),(0,1),(0,1),(0,1),(0,1),(0,2),(0,1),(0,1),(0,1),(0,1),(0,2),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data231 : Reasons := #[(none,none),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,(some 1)),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,(some 5)),(none,(some 3)),(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data232 : Tree := (.tighten data230 data231 (.empty 17))
def data233 : Tree := (.branch 0 2 data229 data232)
theorem good : OrientedCell cell := by
  apply of_settled cell
  apply RootFlat2092.settled cell view (by decide +kernel) cuts (by decide +kernel)
  intro x h
  exact RootWindow2092.sound sys x h data233 (initial sys) h.1 (by decide +kernel)
end RootWindowCases2092.E23P272G0

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 55000000

namespace RootTable23P207Cases2092
def cs : List ℕ := [1,1,4,10,10]
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp at listed
end RootTable23P207Cases2092

namespace RootTable23P208Cases2092
def cs : List ℕ := [1,1,10,23]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,-2),(1,-2),(2,2),(3,-2),(4,-2),(5,1),(6,-2),(7,-2),(8,-2),(9,1),(10,-2),(11,-2),(12,-2),(13,1),(14,-2),(15,1),(16,-2),(17,1),(18,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable23P208Cases2092

namespace RootTable23P218Cases2092
def cs : List ℕ := [1,2,4,10,10]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,2),(1,-2),(2,-2),(3,1),(4,-2),(5,1),(6,-2),(7,-2),(8,-2),(9,-2),(10,-2),(11,1),(12,-2),(13,1),(14,-2),(15,1),(16,-2),(17,1),(18,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable23P218Cases2092

namespace RootTable23P219Cases2092
def cs : List ℕ := [1,2,10,23]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,2),(1,-2),(2,-2),(3,1),(4,-2),(5,-2),(6,-2),(7,-2),(8,-2),(9,1),(10,-2),(11,1),(12,-2),(13,1),(14,-2),(15,1),(16,-2),(17,1),(18,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable23P219Cases2092

namespace RootTable23P234Cases2092
def cs : List ℕ := [2,2,4,10,10]
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp at listed
end RootTable23P234Cases2092

namespace RootTable23P235Cases2092
def cs : List ℕ := [2,2,10,23]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,-2),(1,1),(2,2),(3,1),(4,-2),(5,-2),(6,-2),(7,-2),(8,-2),(9,1),(10,-2),(11,1),(12,-2),(13,1),(14,-2),(15,1),(16,-2),(17,1),(18,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable23P235Cases2092

namespace RootTable23P269Cases2092
def cs : List ℕ := [4,9,10,10]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,-2),(1,1),(2,-2),(3,1),(4,-2),(5,-2),(6,-2),(7,-2),(8,-2),(9,1),(10,-2),(11,1),(12,-2),(13,1),(14,-2),(15,1),(16,-2),(17,1),(18,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable23P269Cases2092

namespace RootTable23P270Cases2092
def cs : List ℕ := [4,10,10,13]
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp at listed
end RootTable23P270Cases2092

namespace RootTable23P271Cases2092
def cs : List ℕ := [9,10,23]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,-2),(1,1),(2,-2),(3,-2),(4,-2),(5,-2),(6,-2),(7,1),(8,-2),(9,1),(10,-2),(11,1),(12,-2),(13,1),(14,-2),(15,1),(16,-2),(17,1),(18,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable23P271Cases2092

namespace RootTable23P272Cases2092
def cs : List ℕ := [10,10,22]
def g0 : Cell := ⟨cs,0,[0,0,0]⟩
theorem cell0 : OrientedCell g0 := RootWindowCases2092.E23P272G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable23P272Cases2092

namespace RootTable23P273Cases2092
def cs : List ℕ := [10,13,23]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,-2),(1,1),(2,-2),(3,-2),(4,-2),(5,-2),(6,-2),(7,1),(8,-2),(9,1),(10,-2),(11,1),(12,-2),(13,1),(14,-2),(15,1),(16,-2),(17,1),(18,-2),(19,1),(20,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable23P273Cases2092

namespace RootSieve2092
open RootTickets2092 RootData2092
def residual23 : List (List ℕ × ℕ) := [(RootTable23P207Cases2092.cs,0),(RootTable23P208Cases2092.cs,0),(RootTable23P218Cases2092.cs,0),(RootTable23P219Cases2092.cs,0),(RootTable23P234Cases2092.cs,0),(RootTable23P235Cases2092.cs,0),(RootTable23P269Cases2092.cs,0),(RootTable23P270Cases2092.cs,0),(RootTable23P271Cases2092.cs,0),(RootTable23P272Cases2092.cs,0),(RootTable23P273Cases2092.cs,0)]
theorem cover23 : ((candidates 23).filter fun p => !(discard p.1)) = residual23 := by decide +kernel
theorem residual_ok23 : ∀ q ∈ residual23, ProfileOK q.1 q.2 := by
  intro q h
  simp only [residual23,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable23P207Cases2092.verified
  · exact RootTable23P208Cases2092.verified
  · exact RootTable23P218Cases2092.verified
  · exact RootTable23P219Cases2092.verified
  · exact RootTable23P234Cases2092.verified
  · exact RootTable23P235Cases2092.verified
  · exact RootTable23P269Cases2092.verified
  · exact RootTable23P270Cases2092.verified
  · exact RootTable23P271Cases2092.verified
  · exact RootTable23P272Cases2092.verified
  · exact RootTable23P273Cases2092.verified

theorem order23 (cs : List ℕ) (z : ℕ) (cap : z≤2) (bag : cs∈bags 14 0 (14-6*z)) (adm : admitted cs z 23) : ProfileOK cs z := by
  have mem := in_candidates (by decide : 23∈RootFinite2092.orders) cap bag adm
  by_cases d : discard cs = true
  · exact discard_ok d
  have h : (cs,z) ∈ residual23 := by
    rw [← cover23]
    exact List.mem_filter.mpr ⟨mem, by simpa using d⟩
  exact residual_ok23 (cs,z) h
end RootSieve2092
end
section
set_option linter.unusedVariables false
open RootTickets2092 RootEqualCases2092 RootData2092
namespace RootTable24Census2092
set_option maxRecDepth 90000
set_option maxHeartbeats 55000000
def entries : List (List ℕ × ℕ) := [([0,0,0,0,0,0,0,0,0,0,0,0],0),([0,0,0,0,0,0,0,0,0,0,3],0),([0,0,0,0,0,0,0,0,3,3],0),([0,0,0,0,0,0,0,0,10],0),([0,0,0,0,0,0,3,3,3],0),([0,0,0,0,0,0,3,10],0),([0,0,0,0,3,3,3,3],0),([0,0,0,0,3,3,10],0),([0,0,0,0,10,10],0),([0,0,3,3,3,3,3],0),([0,0,3,3,3,10],0),([0,0,3,10,10],0),([3,3,3,3,3,3],0),([3,3,3,3,10],0),([3,3,10,10],0),([10,10,10],0)]
theorem equal : candidates 24=entries := by decide +kernel
theorem holds : (candidates 24).all entries.contains=true := by
  rw [equal]
  exact List.all_eq_true.mpr (fun x hx => List.contains_iff_mem.mpr hx)
end RootTable24Census2092

namespace RootStatic2092.E24P8G0
open RootAtlas2092 RootBox2092 RootSingle2092 RootDynamic2092
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def cell : Cell := ⟨[0,0,0,0,10,10],0,[2,0,8,0,0,0]⟩
def cut : Box := ⟨12,#[1,1,1,1,1,1,1,1,4,4,4,4,4,4],#[0,0,1,0,1,1,0,0,0,0,0,0,0,0],#[2,3,3,3,3,3,3,3,3,3]⟩
theorem good : OrientedCell cell := of_settled cell
  (one_box cell cut #[.simple] (by decide +kernel) (by decide +kernel))
end RootStatic2092.E24P8G0

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable24P0Cases2092
def cs : List ℕ := [0,0,0,0,0,0,0,0,0,0,0,0]
def g0 : Cell := ⟨cs,0,[2,0,8,0,32,0,128,0,512,0,2048,0]⟩
theorem obstruct0 : ext cs 0 [2,0,8,0,32,0,128,0,512] := from_linear cs 0 [2,0,8,0,32,0,128,0,512] (.modulo 2 [(1,1),(5,1),(9,1),(13,1),(17,1),(21,1),(23,1)]) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [2,0,8,0,32,0,128,0,512] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,8,0,32,0,128,0,512,0,2048,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable24P0Cases2092

namespace RootTable24P1Cases2092
def cs : List ℕ := [0,0,0,0,0,0,0,0,0,0,3]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨10,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable24P1Cases2092

namespace RootTable24P2Cases2092
def cs : List ℕ := [0,0,0,0,0,0,0,0,3,3]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨8,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable24P2Cases2092

namespace RootTable24P3Cases2092
def cs : List ℕ := [0,0,0,0,0,0,0,0,10]
def g0 : Cell := ⟨cs,0,[2,0,8,0,32,0,128,0,0]⟩
theorem obstruct0 : ext cs 0 [2,0,8,0,32,0,128] := from_linear cs 0 [2,0,8,0,32,0,128] (.modulo 2 [(1,1),(5,1),(9,1),(13,1),(17,1),(19,1)]) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [2,0,8,0,32,0,128] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,8,0,32,0,128,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable24P3Cases2092

namespace RootTable24P4Cases2092
def cs : List ℕ := [0,0,0,0,0,0,3,3,3]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨6,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable24P4Cases2092

namespace RootTable24P5Cases2092
def cs : List ℕ := [0,0,0,0,0,0,3,10]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨6,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable24P5Cases2092

namespace RootTable24P6Cases2092
def cs : List ℕ := [0,0,0,0,3,3,3,3]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨4,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable24P6Cases2092

namespace RootTable24P7Cases2092
def cs : List ℕ := [0,0,0,0,3,3,10]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨4,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable24P7Cases2092

namespace RootTable24P8Cases2092
def cs : List ℕ := [0,0,0,0,10,10]
def g0 : Cell := ⟨cs,0,[2,0,8,0,0,0]⟩
theorem cell0 : OrientedCell g0 := RootStatic2092.E24P8G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,8,0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable24P8Cases2092

namespace RootTable24P9Cases2092
def cs : List ℕ := [0,0,3,3,3,3,3]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable24P9Cases2092

namespace RootTable24P10Cases2092
def cs : List ℕ := [0,0,3,3,3,10]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable24P10Cases2092

namespace RootTable24P11Cases2092
def cs : List ℕ := [0,0,3,10,10]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable24P11Cases2092

namespace RootTable24Group02092
def entries : List (List ℕ × ℕ) := [([0,0,0,0,0,0,0,0,0,0,0,0],0),([0,0,0,0,0,0,0,0,0,0,3],0),([0,0,0,0,0,0,0,0,3,3],0),([0,0,0,0,0,0,0,0,10],0),([0,0,0,0,0,0,3,3,3],0),([0,0,0,0,0,0,3,10],0),([0,0,0,0,3,3,3,3],0),([0,0,0,0,3,3,10],0),([0,0,0,0,10,10],0),([0,0,3,3,3,3,3],0),([0,0,3,3,3,10],0),([0,0,3,10,10],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable24P0Cases2092.verified
  · exact RootTable24P1Cases2092.verified
  · exact RootTable24P2Cases2092.verified
  · exact RootTable24P3Cases2092.verified
  · exact RootTable24P4Cases2092.verified
  · exact RootTable24P5Cases2092.verified
  · exact RootTable24P6Cases2092.verified
  · exact RootTable24P7Cases2092.verified
  · exact RootTable24P8Cases2092.verified
  · exact RootTable24P9Cases2092.verified
  · exact RootTable24P10Cases2092.verified
  · exact RootTable24P11Cases2092.verified
end RootTable24Group02092

namespace RootGround2092.E24P15G0
open RootAtlas2092 RootDynamic2092 RootDual2092 RootAffine2092 RootAffProof2092
set_option maxRecDepth 80000
set_option maxHeartbeats 16000000
def concrete : Problem := ⟨#[⟨[((0,1),true),((0,2),false)],1⟩,⟨[((0,2),true),((0,3),false)],1⟩,⟨[((0,3),true),((0,4),false)],1⟩,⟨[((0,4),true),((0,5),false)],1⟩,⟨[((1,1),true),((1,2),false)],1⟩,⟨[((1,2),true),((1,3),false)],1⟩,⟨[((1,3),true),((1,4),false)],1⟩,⟨[((2,1),true),((2,2),false)],1⟩,⟨[((2,2),true),((2,3),false)],1⟩,⟨[((2,3),true),((2,4),false)],1⟩,⟨[((3,1),true),((3,2),false)],1⟩,⟨[((3,2),true),((3,3),false)],1⟩,⟨[((3,3),true),((3,4),false)],1⟩,⟨[((4,1),true),((4,2),false)],1⟩,⟨[((4,2),true),((4,3),false)],1⟩,⟨[((4,3),true),((4,4),false)],1⟩,⟨[((5,1),true),((5,2),false)],1⟩,⟨[((5,2),true),((5,3),false)],1⟩,⟨[((5,3),true),((5,4),false)],1⟩,⟨[((6,1),true),((6,2),false)],1⟩,⟨[((6,2),true),((6,3),false)],1⟩,⟨[((6,3),true),((6,4),false)],1⟩,⟨[((7,1),true),((7,2),false)],1⟩,⟨[((7,2),true),((7,3),false)],1⟩,⟨[((7,3),true),((7,4),false)],1⟩,⟨[((8,1),true),((8,2),false)],1⟩,⟨[((8,2),true),((8,3),false)],1⟩,⟨[((8,3),true),((8,4),false)],1⟩,⟨[((9,1),true),((9,2),false)],1⟩,⟨[((9,2),true),((9,3),false)],1⟩,⟨[((9,3),true),((9,4),false)],1⟩,⟨[((10,1),true),((10,2),false)],1⟩,⟨[((10,2),true),((10,3),false)],1⟩,⟨[((10,3),true),((10,4),false)],1⟩,⟨[((11,1),true),((11,2),false)],1⟩,⟨[((11,2),true),((11,3),false)],1⟩,⟨[((11,3),true),((11,4),false)],1⟩,⟨[((12,1),true),((12,2),false)],1⟩,⟨[((12,2),true),((12,3),false)],1⟩,⟨[((12,3),true),((12,4),false)],1⟩,⟨[((13,1),true),((13,2),false)],1⟩,⟨[((13,2),true),((13,3),false)],1⟩,⟨[((13,3),true),((13,4),false)],1⟩,⟨[((14,1),true),((14,2),false)],1⟩,⟨[((14,2),true),((14,3),false)],1⟩,⟨[((14,3),true),((14,4),false)],1⟩,⟨[((15,1),true),((15,2),false)],1⟩,⟨[((15,2),true),((15,3),false)],1⟩,⟨[((15,3),true),((15,4),false)],1⟩,⟨[((16,1),true)],1⟩,⟨[],0⟩,⟨[],0⟩,⟨[((0,1),true),((0,2),true),((0,3),true),((0,4),true),((0,5),true),((1,1),true),((1,2),true),((1,3),true),((1,4),true),((2,1),true),((2,2),true),((2,3),true),((2,4),true),((3,1),true),((3,2),true),((3,3),true),((3,4),true),((4,1),true),((4,2),true),((4,3),true),((4,4),true),((5,1),true),((5,2),true),((5,3),true),((5,4),true),((6,1),true),((6,2),true),((6,3),true),((6,4),true),((7,1),true),((7,2),true),((7,3),true),((7,4),true),((8,1),true),((8,2),true),((8,3),true),((8,4),true),((9,1),true),((9,2),true),((9,3),true),((9,4),true)],5⟩,⟨[((0,1),false),((0,2),false),((0,3),false),((0,4),false),((0,5),false),((1,1),false),((1,2),false),((1,3),false),((1,4),false),((2,1),false),((2,2),false),((2,3),false),((2,4),false),((3,1),false),((3,2),false),((3,3),false),((3,4),false),((4,1),false),((4,2),false),((4,3),false),((4,4),false),((5,1),false),((5,2),false),((5,3),false),((5,4),false),((6,1),false),((6,2),false),((6,3),false),((6,4),false),((7,1),false),((7,2),false),((7,3),false),((7,4),false),((8,1),false),((8,2),false),((8,3),false),((8,4),false),((9,1),false),((9,2),false),((9,3),false),((9,4),false)],36⟩,⟨[],0⟩,⟨[],0⟩,⟨[((0,1),true),((0,2),true),((0,3),true),((0,4),true),((0,5),true),((1,1),true),((1,2),true),((1,3),true),((1,4),true),((2,1),true),((2,2),true),((2,3),true),((2,4),true),((3,1),true),((3,2),true),((3,3),true),((3,4),true),((4,1),true),((4,2),true),((4,3),true),((4,4),true),((10,1),true),((10,2),true),((10,3),true),((10,4),true),((11,1),true),((11,2),true),((11,3),true),((11,4),true),((12,1),true),((12,2),true),((12,3),true),((12,4),true),((13,1),true),((13,2),true),((13,3),true),((13,4),true),((14,1),true),((14,2),true),((14,3),true),((14,4),true)],5⟩,⟨[((0,1),false),((0,2),false),((0,3),false),((0,4),false),((0,5),false),((1,1),false),((1,2),false),((1,3),false),((1,4),false),((2,1),false),((2,2),false),((2,3),false),((2,4),false),((3,1),false),((3,2),false),((3,3),false),((3,4),false),((4,1),false),((4,2),false),((4,3),false),((4,4),false),((10,1),false),((10,2),false),((10,3),false),((10,4),false),((11,1),false),((11,2),false),((11,3),false),((11,4),false),((12,1),false),((12,2),false),((12,3),false),((12,4),false),((13,1),false),((13,2),false),((13,3),false),((13,4),false),((14,1),false),((14,2),false),((14,3),false),((14,4),false)],36⟩,⟨[],0⟩,⟨[],0⟩,⟨[((0,1),true),((0,2),true),((0,3),true),((0,4),true),((0,5),true),((5,1),true),((5,2),true),((5,3),true),((5,4),true),((6,1),true),((6,2),true),((6,3),true),((6,4),true),((7,1),true),((7,2),true),((7,3),true),((7,4),true),((8,1),true),((8,2),true),((8,3),true),((8,4),true),((10,1),true),((10,2),true),((10,3),true),((10,4),true),((11,1),true),((11,2),true),((11,3),true),((11,4),true),((12,1),true),((12,2),true),((12,3),true),((12,4),true),((13,1),true),((13,2),true),((13,3),true),((13,4),true),((15,1),true),((15,2),true),((15,3),true),((15,4),true)],5⟩,⟨[((0,1),false),((0,2),false),((0,3),false),((0,4),false),((0,5),false),((5,1),false),((5,2),false),((5,3),false),((5,4),false),((6,1),false),((6,2),false),((6,3),false),((6,4),false),((7,1),false),((7,2),false),((7,3),false),((7,4),false),((8,1),false),((8,2),false),((8,3),false),((8,4),false),((10,1),false),((10,2),false),((10,3),false),((10,4),false),((11,1),false),((11,2),false),((11,3),false),((11,4),false),((12,1),false),((12,2),false),((12,3),false),((12,4),false),((13,1),false),((13,2),false),((13,3),false),((13,4),false),((15,1),false),((15,2),false),((15,3),false),((15,4),false)],36⟩,⟨[],0⟩,⟨[],0⟩,⟨[((1,1),true),((1,2),true),((1,3),true),((1,4),true),((5,1),true),((5,2),true),((5,3),true),((5,4),true),((9,1),true),((9,2),true),((9,3),true),((9,4),true)],4⟩,⟨[((1,1),false),((1,2),false),((1,3),false),((1,4),false),((5,1),false),((5,2),false),((5,3),false),((5,4),false),((9,1),false),((9,2),false),((9,3),false),((9,4),false)],8⟩,⟨[],0⟩,⟨[],0⟩,⟨[((2,1),true),((2,2),true),((2,3),true),((2,4),true),((6,1),true),((6,2),true),((6,3),true),((6,4),true),((9,1),true),((9,2),true),((9,3),true),((9,4),true)],4⟩,⟨[((2,1),false),((2,2),false),((2,3),false),((2,4),false),((6,1),false),((6,2),false),((6,3),false),((6,4),false),((9,1),false),((9,2),false),((9,3),false),((9,4),false)],8⟩,⟨[],0⟩,⟨[],0⟩,⟨[((3,1),true),((3,2),true),((3,3),true),((3,4),true),((10,1),true),((10,2),true),((10,3),true),((10,4),true),((14,1),true),((14,2),true),((14,3),true),((14,4),true)],4⟩,⟨[((3,1),false),((3,2),false),((3,3),false),((3,4),false),((10,1),false),((10,2),false),((10,3),false),((10,4),false),((14,1),false),((14,2),false),((14,3),false),((14,4),false)],8⟩,⟨[],0⟩,⟨[],0⟩,⟨[((4,1),true),((4,2),true),((4,3),true),((4,4),true),((11,1),true),((11,2),true),((11,3),true),((11,4),true),((14,1),true),((14,2),true),((14,3),true),((14,4),true)],4⟩,⟨[((4,1),false),((4,2),false),((4,3),false),((4,4),false),((11,1),false),((11,2),false),((11,3),false),((11,4),false),((14,1),false),((14,2),false),((14,3),false),((14,4),false)],8⟩,⟨[],0⟩,⟨[],0⟩,⟨[((7,1),true),((7,2),true),((7,3),true),((7,4),true),((12,1),true),((12,2),true),((12,3),true),((12,4),true),((15,1),true),((15,2),true),((15,3),true),((15,4),true)],4⟩,⟨[((7,1),false),((7,2),false),((7,3),false),((7,4),false),((12,1),false),((12,2),false),((12,3),false),((12,4),false),((15,1),false),((15,2),false),((15,3),false),((15,4),false)],8⟩,⟨[],0⟩,⟨[],0⟩,⟨[((8,1),true),((8,2),true),((8,3),true),((8,4),true),((13,1),true),((13,2),true),((13,3),true),((13,4),true),((15,1),true),((15,2),true),((15,3),true),((15,4),true)],4⟩,⟨[((8,1),false),((8,2),false),((8,3),false),((8,4),false),((13,1),false),((13,2),false),((13,3),false),((13,4),false),((15,1),false),((15,2),false),((15,3),false),((15,4),false)],8⟩,⟨[],0⟩,⟨[],0⟩],#[#[⟨[((17,1),true),((18,1),true),((21,1),true),((22,1),true),((23,1),true),((24,1),true)],2⟩,⟨[((16,1),false),((19,1),false),((20,1),false)],2⟩,⟨[((16,1),false),((7,1),true)],3⟩,⟨[((17,1),true),((0,1),true),((0,2),true),((0,3),true),((0,4),true),((0,5),true),((1,1),true),((1,2),true),((1,3),true),((1,4),true),((2,1),true),((2,2),true),((2,3),true),((2,4),true),((3,1),true),((3,2),true),((3,3),true),((3,4),true),((4,1),true),((4,2),true),((4,3),true),((4,4),true)],3⟩,⟨[((18,1),true),((0,1),true),((0,2),true),((0,3),true),((0,4),true),((0,5),true),((5,1),true),((5,2),true),((5,3),true),((5,4),true),((6,1),true),((6,2),true),((6,3),true),((6,4),true),((7,2),true),((7,3),true),((7,4),true),((8,1),true),((8,2),true),((8,3),true),((8,4),true)],3⟩,⟨[((19,1),false)],3⟩,⟨[((20,1),false)],3⟩,⟨[((21,1),true),((3,1),true),((3,2),true),((3,3),true),((3,4),true)],3⟩,⟨[((22,1),true),((4,1),true),((4,2),true),((4,3),true),((4,4),true)],3⟩,⟨[((23,1),true),((7,2),true),((7,3),true),((7,4),true)],3⟩,⟨[((24,1),true),((8,1),true),((8,2),true),((8,3),true),((8,4),true)],3⟩],#[⟨[((17,1),true),((21,1),true),((22,1),true)],2⟩,⟨[((16,1),false),((18,1),false),((19,1),false),((20,1),false),((23,1),false),((24,1),false)],2⟩,⟨[((16,1),false),((0,1),true),((0,2),true),((0,3),true),((0,4),true),((0,5),true),((1,1),true),((1,2),true),((1,3),true),((1,4),true),((2,1),true),((2,2),true),((2,3),true),((2,4),true),((3,1),true),((3,2),true),((3,3),true),((3,4),true),((4,1),true),((4,2),true),((4,3),true),((4,4),true)],3⟩,⟨[((17,1),true)],3⟩,⟨[((18,1),false),((0,1),true),((0,2),true),((0,3),true),((0,4),true),((0,5),true),((10,1),true),((10,2),true),((10,3),true),((10,4),true),((11,1),true),((11,2),true),((11,3),true),((11,4),true),((12,1),true),((12,2),true),((12,3),true),((12,4),true),((13,1),true),((13,2),true),((13,3),true),((13,4),true)],3⟩,⟨[((19,1),false),((1,1),true),((1,2),true),((1,3),true),((1,4),true)],3⟩,⟨[((20,1),false),((2,1),true),((2,2),true),((2,3),true),((2,4),true)],3⟩,⟨[((21,1),true)],3⟩,⟨[((22,1),true)],3⟩,⟨[((23,1),false),((12,1),true),((12,2),true),((12,3),true),((12,4),true)],3⟩,⟨[((24,1),false),((13,1),true),((13,2),true),((13,3),true),((13,4),true)],3⟩],#[⟨[((18,1),true),((23,1),true),((24,1),true)],2⟩,⟨[((16,1),false),((17,1),false),((19,1),false),((20,1),false),((21,1),false),((22,1),false)],2⟩,⟨[((16,1),false),((0,1),true),((0,2),true),((0,3),true),((0,4),true),((0,5),true),((5,1),true),((5,2),true),((5,3),true),((5,4),true),((6,1),true),((6,2),true),((6,3),true),((6,4),true),((7,1),true),((7,2),true),((7,3),true),((7,4),true),((8,1),true),((8,2),true),((8,3),true),((8,4),true)],3⟩,⟨[((17,1),false),((0,1),true),((0,2),true),((0,3),true),((0,4),true),((0,5),true),((10,1),true),((10,2),true),((10,3),true),((10,4),true),((11,1),true),((11,2),true),((11,3),true),((11,4),true),((12,1),true),((12,2),true),((12,3),true),((12,4),true),((13,1),true),((13,2),true),((13,3),true),((13,4),true)],3⟩,⟨[((18,1),true)],3⟩,⟨[((19,1),false),((5,1),true),((5,2),true),((5,3),true),((5,4),true)],3⟩,⟨[((20,1),false),((6,1),true),((6,2),true),((6,3),true),((6,4),true)],3⟩,⟨[((21,1),false),((10,1),true),((10,2),true),((10,3),true),((10,4),true)],3⟩,⟨[((22,1),false),((11,1),true),((11,2),true),((11,3),true),((11,4),true)],3⟩,⟨[((23,1),true)],3⟩,⟨[((24,1),true)],3⟩],#[⟨[],2⟩,⟨[((16,1),false),((17,1),false),((18,1),false),((19,1),false),((20,1),false),((21,1),false),((22,1),false),((23,1),false),((24,1),false)],2⟩,⟨[((16,1),false)],3⟩,⟨[((17,1),false)],3⟩,⟨[((18,1),false)],3⟩,⟨[((19,1),false)],3⟩,⟨[((20,1),false)],3⟩,⟨[((21,1),false)],3⟩,⟨[((22,1),false)],3⟩,⟨[((23,1),false)],3⟩,⟨[((24,1),false)],3⟩],#[⟨[((18,1),true),((23,1),true),((24,1),true)],3⟩,⟨[((18,1),false),((23,1),false),((24,1),false)],3⟩,⟨[((7,1),true),((7,2),true),((7,3),true),((7,4),true),((8,1),true),((8,2),true),((8,3),true),((8,4),true)],3⟩,⟨[((12,1),true),((12,2),true),((12,3),true),((12,4),true),((13,1),true),((13,2),true),((13,3),true),((13,4),true)],3⟩,⟨[((18,1),true),((18,1),false),((0,1),true),((0,2),true),((0,3),true),((0,4),true),((0,5),true),((5,1),true),((5,2),true),((5,3),true),((5,4),true),((6,1),true),((6,2),true),((6,3),true),((6,4),true),((10,1),true),((10,2),true),((10,3),true),((10,4),true),((11,1),true),((11,2),true),((11,3),true),((11,4),true)],3⟩,⟨[],3⟩,⟨[],3⟩,⟨[],3⟩,⟨[],3⟩,⟨[((23,1),true),((23,1),false)],3⟩,⟨[((24,1),true),((24,1),false)],3⟩],#[⟨[((16,1),true),((19,1),true),((20,1),true)],3⟩,⟨[((16,1),false),((19,1),false),((20,1),false)],3⟩,⟨[((16,1),true),((16,1),false),((0,1),true),((0,2),true),((0,3),true),((0,4),true),((0,5),true),((3,1),true),((3,2),true),((3,3),true),((3,4),true),((4,1),true),((4,2),true),((4,3),true),((4,4),true),((7,1),true),((7,2),true),((7,3),true),((7,4),true),((8,1),true),((8,2),true),((8,3),true),((8,4),true)],3⟩,⟨[((1,1),true),((1,2),true),((1,3),true),((1,4),true),((2,1),true),((2,2),true),((2,3),true),((2,4),true)],3⟩,⟨[((5,1),true),((5,2),true),((5,3),true),((5,4),true),((6,1),true),((6,2),true),((6,3),true),((6,4),true)],3⟩,⟨[((19,1),true),((19,1),false)],3⟩,⟨[((20,1),true),((20,1),false)],3⟩,⟨[],3⟩,⟨[],3⟩,⟨[],3⟩,⟨[],3⟩]]⟩
def s0 : List Ref := [(.excess 3 0)]
theorem step0 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s0) : False := by
  exact dead concrete s0 [((.excess 3 0),1)] (by decide +kernel) x base ctx
def s1 : List Ref := [(.excess 1 0),(.excess 3 1),(.excess 4 0),(.excess 5 0)]
theorem step1 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s1) : False := by
  exact dead concrete s1 [((.excess 1 0),1),((.excess 3 1),1),((.excess 4 0),1),((.excess 5 0),1)] (by decide +kernel) x base ctx
def s2 : List Ref := [(.excess 1 1),(.excess 4 0),(.excess 5 0)]
theorem step2 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s2) : False := by
  exact dead concrete s2 [((.excess 1 1),1),((.excess 4 0),1),((.excess 5 0),1)] (by decide +kernel) x base ctx
def s3 : List Ref := [(.excess 1 2),(.excess 5 0)]
theorem step3 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s3) : False := by
  exact dead concrete s3 [((.base 53),2),((.base 57),2),((.base 60),1),((.base 64),1),((.base 68),1),((.base 72),1),((.base 76),1),((.excess 1 2),3),((.excess 5 0),3)] (by decide +kernel) x base ctx
def s4 : List Ref := [(.excess 1 3)]
theorem step4 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s4) : False := by
  exact dead concrete s4 [((.excess 1 3),1)] (by decide +kernel) x base ctx
def s5 : List Ref := [(.excess 1 4)]
theorem step5 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s5) : False := by
  exact dead concrete s5 [((.base 52),1),((.base 57),2),((.base 61),2),((.base 72),1),((.base 76),1),((.base 80),1),((.base 84),1),((.excess 1 4),3)] (by decide +kernel) x base ctx
def s6 : List Ref := [(.excess 1 5),(.excess 5 0)]
theorem step6 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s6) : False := by
  exact dead concrete s6 [((.base 53),1),((.base 68),1),((.excess 1 5),1),((.excess 5 0),1)] (by decide +kernel) x base ctx
def s7 : List Ref := [(.excess 1 6),(.excess 5 0)]
theorem step7 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s7) : False := by
  exact dead concrete s7 [((.base 57),1),((.base 72),1),((.excess 1 6),1),((.excess 5 0),1)] (by decide +kernel) x base ctx
def s8 : List Ref := [(.excess 1 7)]
theorem step8 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s8) : False := by
  exact dead concrete s8 [((.excess 1 7),1)] (by decide +kernel) x base ctx
def s9 : List Ref := [(.excess 1 8)]
theorem step9 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s9) : False := by
  exact dead concrete s9 [((.excess 1 8),1)] (by decide +kernel) x base ctx
def s10 : List Ref := [(.excess 1 9)]
theorem step10 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s10) : False := by
  exact dead concrete s10 [((.base 57),1),((.base 72),1),((.excess 1 9),1)] (by decide +kernel) x base ctx
def s11 : List Ref := [(.excess 1 10)]
theorem step11 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s11) : False := by
  exact dead concrete s11 [((.base 57),1),((.base 72),1),((.excess 1 10),1)] (by decide +kernel) x base ctx
def s12 : List Ref := [(.excess 3 1),(.excess 4 0),(.excess 5 0)]
theorem step12 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s12) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 1 (by decide)
  change j<11 at h
  interval_cases j
  · exact step1 x base contrary (inherit concrete x base s1 ((.excess 1 0)::s12) (by decide +kernel) (insert concrete x s12 ctx (.excess 1 0) excessLoad))
  · exact step2 x base contrary (inherit concrete x base s2 ((.excess 1 1)::s12) (by decide +kernel) (insert concrete x s12 ctx (.excess 1 1) excessLoad))
  · exact step3 x base contrary (inherit concrete x base s3 ((.excess 1 2)::s12) (by decide +kernel) (insert concrete x s12 ctx (.excess 1 2) excessLoad))
  · exact step4 x base contrary (inherit concrete x base s4 ((.excess 1 3)::s12) (by decide +kernel) (insert concrete x s12 ctx (.excess 1 3) excessLoad))
  · exact step5 x base contrary (inherit concrete x base s5 ((.excess 1 4)::s12) (by decide +kernel) (insert concrete x s12 ctx (.excess 1 4) excessLoad))
  · exact step6 x base contrary (inherit concrete x base s6 ((.excess 1 5)::s12) (by decide +kernel) (insert concrete x s12 ctx (.excess 1 5) excessLoad))
  · exact step7 x base contrary (inherit concrete x base s7 ((.excess 1 6)::s12) (by decide +kernel) (insert concrete x s12 ctx (.excess 1 6) excessLoad))
  · exact step8 x base contrary (inherit concrete x base s8 ((.excess 1 7)::s12) (by decide +kernel) (insert concrete x s12 ctx (.excess 1 7) excessLoad))
  · exact step9 x base contrary (inherit concrete x base s9 ((.excess 1 8)::s12) (by decide +kernel) (insert concrete x s12 ctx (.excess 1 8) excessLoad))
  · exact step10 x base contrary (inherit concrete x base s10 ((.excess 1 9)::s12) (by decide +kernel) (insert concrete x s12 ctx (.excess 1 9) excessLoad))
  · exact step11 x base contrary (inherit concrete x base s11 ((.excess 1 10)::s12) (by decide +kernel) (insert concrete x s12 ctx (.excess 1 10) excessLoad))
def s13 : List Ref := [(.excess 2 0),(.excess 4 1)]
theorem step13 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s13) : False := by
  exact dead concrete s13 [((.excess 2 0),1),((.excess 4 1),1)] (by decide +kernel) x base ctx
def s14 : List Ref := [(.excess 0 0),(.excess 2 1),(.excess 4 1),(.excess 5 0)]
theorem step14 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s14) : False := by
  exact dead concrete s14 [((.excess 0 0),1),((.excess 2 1),1),((.excess 4 1),1),((.excess 5 0),1)] (by decide +kernel) x base ctx
def s15 : List Ref := [(.excess 2 2),(.excess 5 0)]
theorem step15 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s15) : False := by
  exact dead concrete s15 [((.base 53),2),((.base 56),1),((.base 61),2),((.base 64),1),((.base 68),1),((.base 80),1),((.base 84),1),((.excess 2 2),3),((.excess 5 0),3)] (by decide +kernel) x base ctx
def s16 : List Ref := [(.excess 2 3)]
theorem step16 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s16) : False := by
  exact dead concrete s16 [((.base 52),1),((.base 57),2),((.base 61),2),((.base 72),1),((.base 76),1),((.base 80),1),((.base 84),1),((.excess 2 3),3)] (by decide +kernel) x base ctx
def s17 : List Ref := [(.excess 2 4)]
theorem step17 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s17) : False := by
  exact dead concrete s17 [((.excess 2 4),1)] (by decide +kernel) x base ctx
def s18 : List Ref := [(.excess 2 5),(.excess 5 0)]
theorem step18 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s18) : False := by
  exact dead concrete s18 [((.base 61),1),((.base 84),1),((.excess 2 5),1),((.excess 5 0),1)] (by decide +kernel) x base ctx
def s19 : List Ref := [(.excess 2 6),(.excess 5 0)]
theorem step19 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s19) : False := by
  exact dead concrete s19 [((.base 61),1),((.base 84),1),((.excess 2 6),1),((.excess 5 0),1)] (by decide +kernel) x base ctx
def s20 : List Ref := [(.excess 2 7)]
theorem step20 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s20) : False := by
  exact dead concrete s20 [((.base 57),1),((.base 76),1),((.excess 2 7),1)] (by decide +kernel) x base ctx
def s21 : List Ref := [(.excess 2 8)]
theorem step21 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s21) : False := by
  exact dead concrete s21 [((.base 61),1),((.base 84),1),((.excess 2 8),1)] (by decide +kernel) x base ctx
def s22 : List Ref := [(.excess 2 9)]
theorem step22 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s22) : False := by
  exact dead concrete s22 [((.excess 2 9),1)] (by decide +kernel) x base ctx
def s23 : List Ref := [(.excess 2 10)]
theorem step23 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s23) : False := by
  exact dead concrete s23 [((.excess 2 10),1)] (by decide +kernel) x base ctx
def s24 : List Ref := [(.excess 0 0),(.excess 4 1),(.excess 5 0)]
theorem step24 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s24) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 2 (by decide)
  change j<11 at h
  interval_cases j
  · exact step13 x base contrary (inherit concrete x base s13 ((.excess 2 0)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 2 0) excessLoad))
  · exact step14 x base contrary (inherit concrete x base s14 ((.excess 2 1)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 2 1) excessLoad))
  · exact step15 x base contrary (inherit concrete x base s15 ((.excess 2 2)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 2 2) excessLoad))
  · exact step16 x base contrary (inherit concrete x base s16 ((.excess 2 3)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 2 3) excessLoad))
  · exact step17 x base contrary (inherit concrete x base s17 ((.excess 2 4)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 2 4) excessLoad))
  · exact step18 x base contrary (inherit concrete x base s18 ((.excess 2 5)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 2 5) excessLoad))
  · exact step19 x base contrary (inherit concrete x base s19 ((.excess 2 6)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 2 6) excessLoad))
  · exact step20 x base contrary (inherit concrete x base s20 ((.excess 2 7)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 2 7) excessLoad))
  · exact step21 x base contrary (inherit concrete x base s21 ((.excess 2 8)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 2 8) excessLoad))
  · exact step22 x base contrary (inherit concrete x base s22 ((.excess 2 9)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 2 9) excessLoad))
  · exact step23 x base contrary (inherit concrete x base s23 ((.excess 2 10)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 2 10) excessLoad))
def s25 : List Ref := [(.excess 4 2)]
theorem step25 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s25) : False := by
  exact dead concrete s25 [((.base 53),1),((.base 68),1),((.excess 4 2),1)] (by decide +kernel) x base ctx
def s26 : List Ref := [(.excess 4 3)]
theorem step26 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s26) : False := by
  exact dead concrete s26 [((.base 57),1),((.base 72),1),((.excess 4 3),1)] (by decide +kernel) x base ctx
def s27 : List Ref := [(.excess 4 4)]
theorem step27 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s27) : False := by
  exact dead concrete s27 [((.base 61),1),((.base 80),1),((.excess 4 4),1)] (by decide +kernel) x base ctx
def s28 : List Ref := [(.excess 4 5)]
theorem step28 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s28) : False := by
  exact dead concrete s28 [((.excess 4 5),1)] (by decide +kernel) x base ctx
def s29 : List Ref := [(.excess 4 6)]
theorem step29 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s29) : False := by
  exact dead concrete s29 [((.excess 4 6),1)] (by decide +kernel) x base ctx
def s30 : List Ref := [(.excess 4 7)]
theorem step30 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s30) : False := by
  exact dead concrete s30 [((.excess 4 7),1)] (by decide +kernel) x base ctx
def s31 : List Ref := [(.excess 4 8)]
theorem step31 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s31) : False := by
  exact dead concrete s31 [((.excess 4 8),1)] (by decide +kernel) x base ctx
def s32 : List Ref := [(.excess 4 9)]
theorem step32 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s32) : False := by
  exact dead concrete s32 [((.excess 4 9),1)] (by decide +kernel) x base ctx
def s33 : List Ref := [(.excess 4 10)]
theorem step33 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s33) : False := by
  exact dead concrete s33 [((.excess 4 10),1)] (by decide +kernel) x base ctx
def s34 : List Ref := [(.excess 0 0),(.excess 3 1),(.excess 5 0)]
theorem step34 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s34) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 4 (by decide)
  change j<11 at h
  interval_cases j
  · exact step12 x base contrary (inherit concrete x base s12 ((.excess 4 0)::s34) (by decide +kernel) (insert concrete x s34 ctx (.excess 4 0) excessLoad))
  · exact step24 x base contrary (inherit concrete x base s24 ((.excess 4 1)::s34) (by decide +kernel) (insert concrete x s34 ctx (.excess 4 1) excessLoad))
  · exact step25 x base contrary (inherit concrete x base s25 ((.excess 4 2)::s34) (by decide +kernel) (insert concrete x s34 ctx (.excess 4 2) excessLoad))
  · exact step26 x base contrary (inherit concrete x base s26 ((.excess 4 3)::s34) (by decide +kernel) (insert concrete x s34 ctx (.excess 4 3) excessLoad))
  · exact step27 x base contrary (inherit concrete x base s27 ((.excess 4 4)::s34) (by decide +kernel) (insert concrete x s34 ctx (.excess 4 4) excessLoad))
  · exact step28 x base contrary (inherit concrete x base s28 ((.excess 4 5)::s34) (by decide +kernel) (insert concrete x s34 ctx (.excess 4 5) excessLoad))
  · exact step29 x base contrary (inherit concrete x base s29 ((.excess 4 6)::s34) (by decide +kernel) (insert concrete x s34 ctx (.excess 4 6) excessLoad))
  · exact step30 x base contrary (inherit concrete x base s30 ((.excess 4 7)::s34) (by decide +kernel) (insert concrete x s34 ctx (.excess 4 7) excessLoad))
  · exact step31 x base contrary (inherit concrete x base s31 ((.excess 4 8)::s34) (by decide +kernel) (insert concrete x s34 ctx (.excess 4 8) excessLoad))
  · exact step32 x base contrary (inherit concrete x base s32 ((.excess 4 9)::s34) (by decide +kernel) (insert concrete x s34 ctx (.excess 4 9) excessLoad))
  · exact step33 x base contrary (inherit concrete x base s33 ((.excess 4 10)::s34) (by decide +kernel) (insert concrete x s34 ctx (.excess 4 10) excessLoad))
def s35 : List Ref := [(.excess 3 2)]
theorem step35 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s35) : False := by
  exact dead concrete s35 [((.excess 3 2),1)] (by decide +kernel) x base ctx
def s36 : List Ref := [(.excess 3 3)]
theorem step36 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s36) : False := by
  exact dead concrete s36 [((.excess 3 3),1)] (by decide +kernel) x base ctx
def s37 : List Ref := [(.excess 3 4)]
theorem step37 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s37) : False := by
  exact dead concrete s37 [((.excess 3 4),1)] (by decide +kernel) x base ctx
def s38 : List Ref := [(.excess 3 5)]
theorem step38 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s38) : False := by
  exact dead concrete s38 [((.excess 3 5),1)] (by decide +kernel) x base ctx
def s39 : List Ref := [(.excess 3 6)]
theorem step39 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s39) : False := by
  exact dead concrete s39 [((.excess 3 6),1)] (by decide +kernel) x base ctx
def s40 : List Ref := [(.excess 3 7)]
theorem step40 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s40) : False := by
  exact dead concrete s40 [((.excess 3 7),1)] (by decide +kernel) x base ctx
def s41 : List Ref := [(.excess 3 8)]
theorem step41 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s41) : False := by
  exact dead concrete s41 [((.excess 3 8),1)] (by decide +kernel) x base ctx
def s42 : List Ref := [(.excess 3 9)]
theorem step42 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s42) : False := by
  exact dead concrete s42 [((.excess 3 9),1)] (by decide +kernel) x base ctx
def s43 : List Ref := [(.excess 3 10)]
theorem step43 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s43) : False := by
  exact dead concrete s43 [((.excess 3 10),1)] (by decide +kernel) x base ctx
def s44 : List Ref := [(.excess 0 0),(.excess 5 0)]
theorem step44 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s44) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 3 (by decide)
  change j<11 at h
  interval_cases j
  · exact step0 x base contrary (inherit concrete x base s0 ((.excess 3 0)::s44) (by decide +kernel) (insert concrete x s44 ctx (.excess 3 0) excessLoad))
  · exact step34 x base contrary (inherit concrete x base s34 ((.excess 3 1)::s44) (by decide +kernel) (insert concrete x s44 ctx (.excess 3 1) excessLoad))
  · exact step35 x base contrary (inherit concrete x base s35 ((.excess 3 2)::s44) (by decide +kernel) (insert concrete x s44 ctx (.excess 3 2) excessLoad))
  · exact step36 x base contrary (inherit concrete x base s36 ((.excess 3 3)::s44) (by decide +kernel) (insert concrete x s44 ctx (.excess 3 3) excessLoad))
  · exact step37 x base contrary (inherit concrete x base s37 ((.excess 3 4)::s44) (by decide +kernel) (insert concrete x s44 ctx (.excess 3 4) excessLoad))
  · exact step38 x base contrary (inherit concrete x base s38 ((.excess 3 5)::s44) (by decide +kernel) (insert concrete x s44 ctx (.excess 3 5) excessLoad))
  · exact step39 x base contrary (inherit concrete x base s39 ((.excess 3 6)::s44) (by decide +kernel) (insert concrete x s44 ctx (.excess 3 6) excessLoad))
  · exact step40 x base contrary (inherit concrete x base s40 ((.excess 3 7)::s44) (by decide +kernel) (insert concrete x s44 ctx (.excess 3 7) excessLoad))
  · exact step41 x base contrary (inherit concrete x base s41 ((.excess 3 8)::s44) (by decide +kernel) (insert concrete x s44 ctx (.excess 3 8) excessLoad))
  · exact step42 x base contrary (inherit concrete x base s42 ((.excess 3 9)::s44) (by decide +kernel) (insert concrete x s44 ctx (.excess 3 9) excessLoad))
  · exact step43 x base contrary (inherit concrete x base s43 ((.excess 3 10)::s44) (by decide +kernel) (insert concrete x s44 ctx (.excess 3 10) excessLoad))
def s45 : List Ref := [(.excess 0 1),(.excess 5 0)]
theorem step45 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s45) : False := by
  exact dead concrete s45 [((.excess 0 1),1),((.excess 5 0),1)] (by decide +kernel) x base ctx
def s46 : List Ref := [(.excess 0 2)]
theorem step46 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s46) : False := by
  exact dead concrete s46 [((.excess 0 2),1)] (by decide +kernel) x base ctx
def s47 : List Ref := [(.excess 0 3)]
theorem step47 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s47) : False := by
  exact dead concrete s47 [((.base 53),2),((.base 57),2),((.base 60),1),((.base 64),1),((.base 68),1),((.base 72),1),((.base 76),1),((.excess 0 3),3)] (by decide +kernel) x base ctx
def s48 : List Ref := [(.excess 0 4)]
theorem step48 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s48) : False := by
  exact dead concrete s48 [((.base 53),2),((.base 56),1),((.base 61),2),((.base 64),1),((.base 68),1),((.base 80),1),((.base 84),1),((.excess 0 4),3)] (by decide +kernel) x base ctx
def s49 : List Ref := [(.excess 0 5)]
theorem step49 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s49) : False := by
  exact dead concrete s49 [((.excess 0 5),1)] (by decide +kernel) x base ctx
def s50 : List Ref := [(.excess 0 6)]
theorem step50 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s50) : False := by
  exact dead concrete s50 [((.excess 0 6),1)] (by decide +kernel) x base ctx
def s51 : List Ref := [(.excess 0 7)]
theorem step51 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s51) : False := by
  exact dead concrete s51 [((.base 53),1),((.base 64),1),((.excess 0 7),1)] (by decide +kernel) x base ctx
def s52 : List Ref := [(.excess 0 8)]
theorem step52 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s52) : False := by
  exact dead concrete s52 [((.base 53),1),((.base 68),1),((.excess 0 8),1)] (by decide +kernel) x base ctx
def s53 : List Ref := [(.excess 0 9)]
theorem step53 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s53) : False := by
  exact dead concrete s53 [((.base 53),1),((.base 64),1),((.excess 0 9),1)] (by decide +kernel) x base ctx
def s54 : List Ref := [(.excess 0 10)]
theorem step54 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s54) : False := by
  exact dead concrete s54 [((.base 53),1),((.base 68),1),((.excess 0 10),1)] (by decide +kernel) x base ctx
def s55 : List Ref := [(.excess 5 0)]
theorem step55 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s55) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 0 (by decide)
  change j<11 at h
  interval_cases j
  · exact step44 x base contrary (inherit concrete x base s44 ((.excess 0 0)::s55) (by decide +kernel) (insert concrete x s55 ctx (.excess 0 0) excessLoad))
  · exact step45 x base contrary (inherit concrete x base s45 ((.excess 0 1)::s55) (by decide +kernel) (insert concrete x s55 ctx (.excess 0 1) excessLoad))
  · exact step46 x base contrary (inherit concrete x base s46 ((.excess 0 2)::s55) (by decide +kernel) (insert concrete x s55 ctx (.excess 0 2) excessLoad))
  · exact step47 x base contrary (inherit concrete x base s47 ((.excess 0 3)::s55) (by decide +kernel) (insert concrete x s55 ctx (.excess 0 3) excessLoad))
  · exact step48 x base contrary (inherit concrete x base s48 ((.excess 0 4)::s55) (by decide +kernel) (insert concrete x s55 ctx (.excess 0 4) excessLoad))
  · exact step49 x base contrary (inherit concrete x base s49 ((.excess 0 5)::s55) (by decide +kernel) (insert concrete x s55 ctx (.excess 0 5) excessLoad))
  · exact step50 x base contrary (inherit concrete x base s50 ((.excess 0 6)::s55) (by decide +kernel) (insert concrete x s55 ctx (.excess 0 6) excessLoad))
  · exact step51 x base contrary (inherit concrete x base s51 ((.excess 0 7)::s55) (by decide +kernel) (insert concrete x s55 ctx (.excess 0 7) excessLoad))
  · exact step52 x base contrary (inherit concrete x base s52 ((.excess 0 8)::s55) (by decide +kernel) (insert concrete x s55 ctx (.excess 0 8) excessLoad))
  · exact step53 x base contrary (inherit concrete x base s53 ((.excess 0 9)::s55) (by decide +kernel) (insert concrete x s55 ctx (.excess 0 9) excessLoad))
  · exact step54 x base contrary (inherit concrete x base s54 ((.excess 0 10)::s55) (by decide +kernel) (insert concrete x s55 ctx (.excess 0 10) excessLoad))
def s56 : List Ref := [(.excess 5 1)]
theorem step56 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s56) : False := by
  exact dead concrete s56 [((.base 49),1),((.excess 5 1),1)] (by decide +kernel) x base ctx
def s57 : List Ref := [(.excess 5 2)]
theorem step57 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s57) : False := by
  exact dead concrete s57 [((.base 53),1),((.base 64),1),((.excess 5 2),1)] (by decide +kernel) x base ctx
def s58 : List Ref := [(.excess 5 3)]
theorem step58 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s58) : False := by
  exact dead concrete s58 [((.base 57),1),((.base 72),1),((.excess 5 3),1)] (by decide +kernel) x base ctx
def s59 : List Ref := [(.excess 5 4)]
theorem step59 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s59) : False := by
  exact dead concrete s59 [((.base 61),1),((.base 84),1),((.excess 5 4),1)] (by decide +kernel) x base ctx
def s60 : List Ref := [(.excess 5 5)]
theorem step60 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s60) : False := by
  exact dead concrete s60 [((.excess 5 5),1)] (by decide +kernel) x base ctx
def s61 : List Ref := [(.excess 5 6)]
theorem step61 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s61) : False := by
  exact dead concrete s61 [((.excess 5 6),1)] (by decide +kernel) x base ctx
def s62 : List Ref := [(.excess 5 7)]
theorem step62 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s62) : False := by
  exact dead concrete s62 [((.excess 5 7),1)] (by decide +kernel) x base ctx
def s63 : List Ref := [(.excess 5 8)]
theorem step63 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s63) : False := by
  exact dead concrete s63 [((.excess 5 8),1)] (by decide +kernel) x base ctx
def s64 : List Ref := [(.excess 5 9)]
theorem step64 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s64) : False := by
  exact dead concrete s64 [((.excess 5 9),1)] (by decide +kernel) x base ctx
def s65 : List Ref := [(.excess 5 10)]
theorem step65 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s65) : False := by
  exact dead concrete s65 [((.excess 5 10),1)] (by decide +kernel) x base ctx
def s66 : List Ref := []
theorem step66 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s66) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 5 (by decide)
  change j<11 at h
  interval_cases j
  · exact step55 x base contrary (inherit concrete x base s55 ((.excess 5 0)::s66) (by decide +kernel) (insert concrete x s66 ctx (.excess 5 0) excessLoad))
  · exact step56 x base contrary (inherit concrete x base s56 ((.excess 5 1)::s66) (by decide +kernel) (insert concrete x s66 ctx (.excess 5 1) excessLoad))
  · exact step57 x base contrary (inherit concrete x base s57 ((.excess 5 2)::s66) (by decide +kernel) (insert concrete x s66 ctx (.excess 5 2) excessLoad))
  · exact step58 x base contrary (inherit concrete x base s58 ((.excess 5 3)::s66) (by decide +kernel) (insert concrete x s66 ctx (.excess 5 3) excessLoad))
  · exact step59 x base contrary (inherit concrete x base s59 ((.excess 5 4)::s66) (by decide +kernel) (insert concrete x s66 ctx (.excess 5 4) excessLoad))
  · exact step60 x base contrary (inherit concrete x base s60 ((.excess 5 5)::s66) (by decide +kernel) (insert concrete x s66 ctx (.excess 5 5) excessLoad))
  · exact step61 x base contrary (inherit concrete x base s61 ((.excess 5 6)::s66) (by decide +kernel) (insert concrete x s66 ctx (.excess 5 6) excessLoad))
  · exact step62 x base contrary (inherit concrete x base s62 ((.excess 5 7)::s66) (by decide +kernel) (insert concrete x s66 ctx (.excess 5 7) excessLoad))
  · exact step63 x base contrary (inherit concrete x base s63 ((.excess 5 8)::s66) (by decide +kernel) (insert concrete x s66 ctx (.excess 5 8) excessLoad))
  · exact step64 x base contrary (inherit concrete x base s64 ((.excess 5 9)::s66) (by decide +kernel) (insert concrete x s66 ctx (.excess 5 9) excessLoad))
  · exact step65 x base contrary (inherit concrete x base s65 ((.excess 5 10)::s66) (by decide +kernel) (insert concrete x s66 ctx (.excess 5 10) excessLoad))
theorem closed (x : Values) (base : Base concrete x) : ¬NoCut concrete x := fun no => step66 x base no (by simp [Assumed,s66])
def cell : Cell := ⟨[10,10,10],0,[0,0,0]⟩
def view : RootFlat2092.View := ⟨0,1,[0,1,2,3,4,5,6,7,8],[⟨0,true,false,[(2,(.choice 0 1)),(3,(.choice 1 1)),(4,(.choice 2 1)),(5,(.choice 3 1)),(6,(.choice 4 1)),(7,(.choice 5 1)),(8,(.choice 6 1)),(9,(.choice 7 1)),(10,(.choice 8 1))],[(0,.never),(1,.never)],[]⟩,⟨1,true,false,[(2,(.choice 0 0)),(3,(.choice 1 0)),(4,(.choice 2 0)),(5,(.choice 3 0)),(6,(.choice 4 0)),(7,(.choice 5 0)),(8,(.choice 6 0)),(9,(.choice 7 0)),(10,(.choice 8 0))],[(0,.never),(1,.never)],[]⟩,⟨2,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never),(8,.never),(9,.never),(10,.never)],[(0,(.choice 0 1)),(1,(.choice 0 0))],[0,1,2,3,4,5,6,7,8,9]⟩,⟨3,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never),(8,.never),(9,.never),(10,.never)],[(0,(.choice 1 1)),(1,(.choice 1 0))],[0,1,2,3,4,10,11,12,13,14]⟩,⟨4,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never),(8,.never),(9,.never),(10,.never)],[(0,(.choice 2 1)),(1,(.choice 2 0))],[0,5,6,7,8,10,11,12,13,15]⟩,⟨5,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never),(8,.never),(9,.never),(10,.never)],[(0,(.choice 3 1)),(1,(.choice 3 0))],[1,5,9]⟩,⟨6,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never),(8,.never),(9,.never),(10,.never)],[(0,(.choice 4 1)),(1,(.choice 4 0))],[2,6,9]⟩,⟨7,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never),(8,.never),(9,.never),(10,.never)],[(0,(.choice 5 1)),(1,(.choice 5 0))],[3,10,14]⟩,⟨8,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never),(8,.never),(9,.never),(10,.never)],[(0,(.choice 6 1)),(1,(.choice 6 0))],[4,11,14]⟩,⟨9,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never),(8,.never),(9,.never),(10,.never)],[(0,(.choice 7 1)),(1,(.choice 7 0))],[7,12,15]⟩,⟨10,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never),(8,.never),(9,.never),(10,.never)],[(0,(.choice 8 1)),(1,(.choice 8 0))],[8,13,15]⟩],[(.leaf 0 0 5),(.leaf 1 1 4),(.leaf 2 2 4),(.leaf 3 3 4),(.leaf 4 4 4),(.leaf 5 5 4),(.leaf 6 6 4),(.leaf 7 7 4),(.leaf 8 8 4),(.leaf 9 9 4),(.leaf 10 10 4),(.leaf 11 11 4),(.leaf 12 12 4),(.leaf 13 13 4),(.leaf 14 14 4),(.leaf 15 15 4),(.switch 16 0),(.switch 17 1),(.switch 18 2),(.switch 19 3),(.switch 20 4),(.switch 21 5),(.switch 22 6),(.switch 23 7),(.switch 24 8)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],#[5,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,1,1,1,1,1,1,1,1],#[⟨[],0⟩,⟨[0,1,2,3,4,5,6,7,8,9],5⟩,⟨[],0⟩,⟨[0,1,2,3,4,10,11,12,13,14],5⟩,⟨[],0⟩,⟨[0,5,6,7,8,10,11,12,13,15],5⟩,⟨[],0⟩,⟨[1,5,9],4⟩,⟨[],0⟩,⟨[2,6,9],4⟩,⟨[],0⟩,⟨[3,10,14],4⟩,⟨[],0⟩,⟨[4,11,14],4⟩,⟨[],0⟩,⟨[7,12,15],4⟩,⟨[],0⟩,⟨[8,13,15],4⟩,⟨[],0⟩]⟩
def structureData : Shape := ⟨[⟨0,0,5⟩,⟨1,1,4⟩,⟨2,2,4⟩,⟨3,3,4⟩,⟨4,4,4⟩,⟨5,5,4⟩,⟨6,6,4⟩,⟨7,7,4⟩,⟨8,8,4⟩,⟨9,9,4⟩,⟨10,10,4⟩,⟨11,11,4⟩,⟨12,12,4⟩,⟨13,13,4⟩,⟨14,14,4⟩,⟨15,15,4⟩],[16,17,18,19,20,21,22,23,24]⟩
def colors : Array Policy := #[⟨101,#[31,15,15,15,15,15,15,14,15,15,0,0,0,0,0,0]⟩,⟨1653,#[0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15]⟩,⟨493,#[0,15,15,15,15,0,0,0,0,15,0,0,0,0,15,0]⟩,⟨2045,#[31,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]⟩,⟨1552,#[0,0,0,0,0,0,0,15,15,0,0,0,15,15,0,15]⟩,⟨100,#[0,15,15,0,0,15,15,0,0,15,0,0,0,0,0,0]⟩]
theorem eliminated : OrientedCell cell := by
  apply from_problem cell view structureData colors (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have eq : problem view structureData colors=concrete := by decide +kernel
  rw [eq]; exact closed
end RootGround2092.E24P15G0

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable24P12Cases2092
def cs : List ℕ := [3,3,3,3,3,3]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable24P12Cases2092

namespace RootTable24P13Cases2092
def cs : List ℕ := [3,3,3,3,10]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable24P13Cases2092

namespace RootTable24P14Cases2092
def cs : List ℕ := [3,3,10,10]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable24P14Cases2092

namespace RootTable24P15Cases2092
def cs : List ℕ := [10,10,10]
def g0 : Cell := ⟨cs,0,[0,0,0]⟩
theorem cell0 : OrientedCell g0 := RootGround2092.E24P15G0.eliminated
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable24P15Cases2092

namespace RootTable24Group12092
def entries : List (List ℕ × ℕ) := [([3,3,3,3,3,3],0),([3,3,3,3,10],0),([3,3,10,10],0),([10,10,10],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact RootTable24P12Cases2092.verified
  · exact RootTable24P13Cases2092.verified
  · exact RootTable24P14Cases2092.verified
  · exact RootTable24P15Cases2092.verified
end RootTable24Group12092

namespace RootAllTable2092
open RootTickets2092 RootEqualCases2092 RootData2092
set_option maxRecDepth 90000
set_option maxHeartbeats 50000000
theorem order24 (cs : List ℕ) (z : ℕ) (cap : z≤2) (bag : cs∈bags 14 0 (14-6*z)) (adm : admitted cs z 24) : ProfileOK cs z := by
  have mem := in_candidates (by decide : 24∈RootFinite2092.orders) cap bag adm
  have found := List.contains_iff_mem.mp (List.all_eq_true.mp RootTable24Census2092.holds _ mem)
  have join {l r : List (List ℕ × ℕ)}
      (left : ∀ q∈l,ProfileOK q.1 q.2) (right : ∀ q∈r,ProfileOK q.1 q.2) :
      ∀ q∈l++r,ProfileOK q.1 q.2 := by
    intro q h
    exact (List.mem_append.mp h).elim (left q) (right q)
  exact (join RootTable24Group02092.verified RootTable24Group12092.verified) (cs,z) found
end RootAllTable2092
end

open scoped Classical in
open RootSieve2092 RootEqualCases2092 RootTickets2092 in
theorem two_root_balanced_split_from_four_filtered_orders
    (cases : ∀ n ∈ ({9,10,16,17} : Finset ℕ), ∀ c ∈ outstanding n, RootDynamic2092.OrientedCell c)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a b : V)
    (roots : a≠b) (noEdge : ¬G.Adj a b)
    (dom : ∀ v, v≠a → v≠b → G.degree v≠3 → G.Adj v a ∨ G.Adj v b)
    (together : ∀ T : Finset V, a∉T → b∉T → ¬graph_is_d_cut G 2 T)
    (cheap : 7*G.edgeFinset.card < 15*(Fintype.card V-2)+8) :
    ∃ T : Finset V, a∈T ∧ b∉T ∧ graph_is_d_cut G 2 T ∧
      (G.neighborFinset a \ T).card ≤ 1 ∧ (G.neighborFinset b ∩ T).card ≤ 1 := by
  classical
  suffices RootFinite2092.splitRoot G a b by
    obtain ⟨T,red,blue,cut,la,lb⟩ := this
    refine ⟨T,red,blue,cut,?_,?_⟩
    · have eq : ImmuneMixed2092.opp (G.neighborFinset a) (T:Set V) a=G.neighborFinset a \ T := by
        ext v; simp [ImmuneMixed2092.opp,red]
      simpa only [RootPeel2092.cross,eq] using la
    · have eq : ImmuneMixed2092.opp (G.neighborFinset b) (T:Set V) b=G.neighborFinset b ∩ T := by
        ext v; simp [ImmuneMixed2092.opp,blue]
      simpa only [RootPeel2092.cross,eq] using lb
  apply RootPrice2092.peel 8 _ (Fintype.card V) G a b rfl roots noEdge dom together cheap
  intro W _ _ K u w none ne non reach pinned price
  have small := (RootHost2092.rooted_orders K ne non reach pinned price).resolve_right none
  have opts : (2≤Fintype.card W ∧ Fintype.card W≤8) ∨ Fintype.card W%7=4 ∨
      Fintype.card W%7=5 ∨ Fintype.card W%7=6 ∨ Fintype.card W=23 ∨ Fintype.card W=24 ∨
      Fintype.card W ∈ ({9,10,16,17}:Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at small ⊢
    omega
  rcases opts with low|h4|h5|h6|h23|h24|h
  · exact RootModulo2092.up_to_eight K u w ne non pinned price low.1 low.2
  · exact RootTerminal2092.split4 K u w h4 ne non reach pinned price
  · exact RootTerminal2092.split5 K u w h5 ne non reach pinned price
  · exact RootModulo2092.six_split K u w h6 ne non reach pinned price
  · apply bare_from_cases K u w none ne non reach pinned price
    rw [h23]
    exact RootSieve2092.order23
  · apply bare_from_cases K u w none ne non reach pinned price
    rw [h24]
    exact RootAllTable2092.order24
  · apply bare_from_cases K u w none ne non reach pinned price
    intro cs z cap bag adm
    exact RootSieve2092.filtered (cases _ h) (in_candidates small cap bag adm)
