import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeActiveDividers
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeVoterDescent
import AFTD.Kb.GameTheoryEconomics.EpmmsFirstFailingExtension
import AFTD.Kb.GameTheoryEconomics.EpmmsUpperRecutSystem
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoDividersInPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Wt

/-!
# epmms_two_missing_from_designated_peak

Topic: fair_division   Node: d609ace4556b

Provenance: helper lemma. OP-3130, arXiv:2612.06515, Section 6 and Appendix A. Compare arXiv:2612.28336, Sections 3 and 4.2.

In a finite system of supported families failing Hall, assume upper redivision is available to the voters in D and to j. Some peak neighborhood contains D, with |D| at least two, but none also contains j. Then some peak covering D contains a deficient family missing at least two of D, even with unrestricted support by voters outside D.
-/

set_option maxHeartbeats 3000000
open E3130 Finset
namespace E3130.Project
variable {I B : Type} [DecidableEq I] [DecidableEq B]
  {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)}
  {P Q R T L K : Finset B} {D : Finset I} {i j : I}

lemma inside (kp : peak d P K) (rp : R ⊆ P) (rt : tightBlock d R)
    (sb : D ⊆ nb d K) (sr : D ⊆ nb d R) (ne : D.Nonempty) :
    tightBlock d (K ∩ R) ∧ D ⊆ nb d (K ∩ R) := by
  have sg := supergap d K R
  have ub := kp.2 _ (union_subset kp.1 rp)
  have le := nonpos rt.2.1 (show K ∩ R ⊆ R from inter_subset_right)
  have ze := rt.2.2
  have eq : gap d (K ∩ R) = 0 := by omega
  have sub := show nb d (K ∩ R) ⊆ nb d K ∩ nb d R from
    subset_inter (E3130.mono d inter_subset_left) (E3130.mono d inter_subset_right)
  have same : nb d (K ∩ R) = nb d K ∩ nb d R := by
    have e := card_union_add_card_inter (nb d K) (nb d R)
    have f := card_union_add_card_inter K R
    unfold gap at eq ze ub
    rw [nb_union] at ub
    exact eq_of_subset_of_card_le sub (by omega)
  have dn := (subset_inter sb sr).trans (subset_of_eq same.symm)
  obtain ⟨a,ha⟩ := ne
  obtain ⟨b,hb,_⟩ := mem_biUnion.mp (dn ha)
  exact ⟨⟨⟨b,hb⟩,fun A h => rt.2.1 A (h.trans inter_subset_right),eq⟩,dn⟩

def seen (d : B → Finset I) (C : Finset (Finset B)) (D : Finset I) (L : Finset B) :=
  ∃ P ∈ C, ∃ T, peak d P T ∧ D ⊆ nb d T ∧ T ⊆ L

def avoid (d : B → Finset I) (C : Finset (Finset B)) (D : Finset I) (j : I) :=
  ∀ P ∈ C, ∀ T, peak d P T → D ⊆ nb d T → j ∉ nb d T

lemma seenOfCut (miss : avoid d C D j) (q : Q ∈ C)
    (cut : ∀ b ∈ Q, b ∉ L → j ∈ d b)
    (pt : peak d Q T) (st : D ⊆ nb d T) : seen d C D L := by
  exact ⟨Q,q,T,pt,st,fun b hb => Classical.byContradiction fun no =>
    miss _ q _ pt st (incl hb (cut b (pt.1 hb) no))⟩

lemma earlier (g : E3130.Local.system d v C (insert j D)) (miss : avoid d C D j)
    (p : P ∈ C) (pt : peak d P T) (st : D ⊆ nb d T)
    {z : B} (zt : z ∈ T) (tl : T.erase z ⊆ L)
    (lo : lowerBlock (v j) P (P ∩ L))
    (absent : ¬ seen d C D L) : ∃ K ⊆ T.erase z, peak d P K := by
  by_contra no
  have small (X : Finset B) (xp : X ⊆ P) (zx : z ∉ X) : gap d X < gap d T := by
    by_contra! ge
    have sg := supergap d T X
    have ub := pt.2 _ (union_subset pt.1 xp)
    refine no ⟨T ∩ X,?_,inter_subset_left.trans pt.1,?_⟩
    · intro b hb
      obtain ⟨bt,bx⟩ := mem_inter.mp hb
      exact mem_erase.mpr ⟨fun e => zx (e ▸ bx),bt⟩
    intro Z hz
    have l := pt.2 Z hz
    omega
  have zl : z ∉ L := by
    intro hz
    apply absent
    refine ⟨P,p,T,pt,st,?_⟩
    intro b hb
    by_cases e : b = z
    · exact e ▸ hz
    exact tl (mem_erase.mpr ⟨e,hb⟩)
  let A := T.erase z
  have ap : A ⊆ P := (erase_subset _ _).trans pt.1
  have ae : nb d A = nb d T ∧ gap d A + 1 = gap d T := by
    have sub := E3130.mono d (show A ⊆ T from erase_subset _ _)
    have low := small A ap (notMem_erase _ _)
    have ca : A.card + 1 = T.card := card_erase_add_one zt
    have le := card_le_card sub
    unfold gap at low ⊢
    exact ⟨eq_of_subset_of_card_le sub (by omega),by omega⟩
  obtain ⟨Q,q,lq,new⟩ := E3130.Local.redraw g p j (mem_insert_self _ _) _ inter_subset_left lo
  obtain ⟨U,up⟩ := has_peak d Q
  have atp : peak d (P ∩ L) A := by
    refine ⟨subset_inter ap tl,fun X hx => ?_⟩
    have s := small X (hx.trans inter_subset_left) (fun h => zl (mem_inter.mp (hx h)).2)
    have e := ae.2
    omega
  have vp := peakAlong up lq atp
  apply absent
  exact seenOfCut miss q (fun b hb nb => new b hb (fun a => nb (mem_inter.mp a).2))
    vp (st.trans ((subset_of_eq ae.1.symm).trans (E3130.mono d subset_union_left)))




lemma cross (g : E3130.Local.system d v C (insert j D)) (miss : avoid d C D j)
    (q : Q ∈ C) (rt : tightBlock d R) (rq : R ⊆ Q) (rl : R ⊆ L)
    (hi : hits d Q i) (sb : D.erase i ⊆ nb d R)
    (lo : lowerBlock (v j) Q (Q ∩ L)) : seen d C D L := by
  have rql : R ⊆ Q ∩ L := subset_inter rq rl
  by_cases hall : halls d (Q ∩ L)
  · obtain ⟨F,fq,lf,hf,fl,W,wf,wt,all⟩ := epmms_first_failing_extension d (v j) Q
      (g.supported Q q) (g.fails Q q) (Q ∩ L) inter_subset_left hall lo
    have iw := all _ hi
    obtain ⟨Y,y,fy,n⟩ := E3130.Local.redraw g q j (mem_insert_self _ _) F fq fl
    obtain ⟨U,up⟩ := has_peak d Y
    have jn := hitOfCut hf n U up.1 (posgap up (g.fails Y y))
    have vp := adjoinTight (adjoinTight up (wf.trans fy) wt) (rql.trans (lf.trans fy)) rt
    exfalso
    refine miss _ y _ vp ?_ (E3130.mono d (subset_union_right.trans subset_union_right) jn)
    intro a ha
    by_cases e : a = i
    · subst a
      exact E3130.mono d (subset_union_left.trans subset_union_right) iw
    exact E3130.mono d subset_union_left (sb (mem_erase.mpr ⟨e,ha⟩))
  obtain ⟨X,xp⟩ := has_peak d (Q ∩ L)
  have ix := hi _ (xp.1.trans inter_subset_left) (posgap xp hall)
  obtain ⟨Y,y,ly,n⟩ := E3130.Local.redraw g q j (mem_insert_self _ _) _ inter_subset_left lo
  obtain ⟨U,up⟩ := has_peak d Y
  have vp := adjoinTight (peakAlong up ly xp) (rql.trans ly) rt
  refine seenOfCut miss y (fun b hb bn => n b hb (fun a => bn (mem_inter.mp a).2)) vp ?_
  intro a ha
  by_cases e : a = i
  · subst a
    exact E3130.mono d (subset_union_left.trans subset_union_right) ix
  exact E3130.mono d subset_union_left (sb (mem_erase.mpr ⟨e,ha⟩))

lemma projected (g : E3130.Local.system d v C (insert j D)) (miss : avoid d C D j)
    (p : P ∈ C) (kp : peak d P K) (kl : K ⊆ L)
    (di : i ∈ D) (ik : i ∉ nb d K) (two : 1 < D.card)
    (lo : ∀ Q, lowerBlock (v j) Q (Q ∩ L))
    (absent : ¬ seen d C D L) :
    ∃ X ⊆ K, 0 < gap d X ∧ ∃ a ∈ D, a ≠ i ∧ a ∉ nb d X := by
  by_contra! large
  have hit (X : Finset B) (hx : X ⊆ P) (gt : 0 < gap d X) : D.erase i ⊆ nb d X := by
    have sg := supergap d K X
    have ub := kp.2 _ (union_subset kp.1 hx)
    have pos : 0 < gap d (K ∩ X) := by omega
    intro a ha
    obtain ⟨ne,ad⟩ := mem_erase.mp ha
    exact E3130.mono d inter_subset_right (large _ inter_subset_left pos _ ad ne)
  let Z := P.filter fun b => i ∉ d b
  have zp : Z ⊆ P := filter_subset _ _
  have fail : ¬ halls d Z := by
    intro h
    have kz : K ⊆ Z := fun b hb => mem_filter.mpr ⟨kp.1 hb,fun ib => ik (incl hb ib)⟩
    exact (posgap kp (g.fails _ p)).not_ge (nonpos h kz)
  obtain ⟨F,fz,_,hf,fl,R,rf,rt,all⟩ := epmms_first_failing_extension d (v i) Z
    (fun b hb => g.supported _ p b (zp hb)) fail ∅ (empty_subset _)
    (by intro A ha; simp [subset_empty.mp ha]) (by simp [lowerBlock])
  have fp := fz.trans zp
  obtain ⟨Q,q,fq,new⟩ := g.cut P p i (mem_insert_of_mem di) F fp
    (fun a ha b hb bf ib => fl _ ha _ (mem_filter.mpr ⟨hb,ib⟩) bf)
  have sr : D.erase i ⊆ nb d R :=
    fun a ha => all a (fun X hx gt => hit X (hx.trans zp) gt ha)
  have sk := hit K kp.1 (posgap kp (g.fails _ p))
  have ne : (D.erase i).Nonempty := by
    have := card_erase_add_one di
    exact card_pos.mp (by omega)
  obtain ⟨tt,sb⟩ := inside kp (rf.trans fp) rt sk sr ne
  exact absent (cross g miss q tt (inter_subset_right.trans (rf.trans fq))
    (inter_subset_left.trans kl) (hitOfCut hf new) sb (lo Q))

end E3130.Project
open E3130.Project

theorem epmms_two_missing_from_designated_peak {I B : Type} [DecidableEq I] [DecidableEq B] [Fintype B]
    {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)}
    (D : Finset I) (j : I) (g : E3130.Local.system d v C (insert j D))
    (two : 1 < D.card)
    (init : ∃ P ∈ C, ∃ T, peak d P T ∧ D ⊆ nb d T)
    (miss : ∀ P ∈ C, ∀ T, peak d P T → D ⊆ nb d T → j ∉ nb d T) :
    ∃ P ∈ C, ∃ T, peak d P T ∧ D ⊆ nb d T ∧
      ∃ X ⊆ T, 0 < gap d X ∧ 2 ≤ (D \ nb d X).card := by
  classical
  let H := univ.filter fun L : Finset B => seen d C D L ∧ lowerBlock (v j) univ L
  have hn : H.Nonempty := by
    obtain ⟨P,p,T,pt,st⟩ := init
    exact ⟨univ,mem_filter.mpr ⟨mem_univ _,⟨P,p,T,pt,st,subset_univ _⟩,
      fun _ _ b _ no => (no (mem_univ b)).elim⟩⟩
  obtain ⟨L,hl,least⟩ := exists_min_image H Finset.card hn
  obtain ⟨⟨P,p,T,pt,st,tl⟩,low⟩ := (mem_filter.mp hl).2
  have tn : T.Nonempty := by
    have h := posgap pt (g.fails _ p)
    unfold gap at h
    exact card_pos.mp (by omega)
  obtain ⟨z,zl,top⟩ := exists_max_image L (v j) (tn.mono tl)
  have bound (Q : Finset B) : lowerBlock (v j) Q (Q ∩ L.erase z) := by
    intro a ha b hb no
    have al := (mem_erase.mp (mem_inter.mp ha).2).2
    by_cases bz : b = z
    · exact bz.symm ▸ top a al
    exact low a al b (mem_univ _) (fun bl => no (mem_inter.mpr ⟨hb,mem_erase.mpr ⟨bz,bl⟩⟩))
  have absent : ¬ seen d C D (L.erase z) := by
    intro ocur
    have cut : lowerBlock (v j) univ (L.erase z) := by
      simpa using bound univ
    exact (card_erase_lt_of_mem zl).not_ge (least _ (mem_filter.mpr ⟨mem_univ _,ocur,cut⟩))
  have zt : z ∈ T := by
    by_contra no
    exact absent ⟨P,p,T,pt,st,fun b hb => mem_erase.mpr ⟨fun e => no (e ▸ hb),tl hb⟩⟩
  obtain ⟨K,kt,kp⟩ := earlier g miss p pt st zt (erase_subset_erase z tl) (bound P) absent
  have kl := kt.trans (erase_subset_erase z tl)
  obtain ⟨i,di,ik⟩ := not_subset.mp (show ¬ D ⊆ nb d K from fun s => absent ⟨P,p,K,kp,s,kl⟩)
  obtain ⟨X,xk,hx,a,ad,ne,ax⟩ := projected g miss p kp kl di ik two bound absent
  refine ⟨P,p,T,pt,st,X,xk.trans (kt.trans (erase_subset z T)),hx,?_⟩
  have sub : ({a,i} : Finset I) ⊆ D \ nb d X :=
    insert_subset (mem_sdiff.mpr ⟨ad,ax⟩) (singleton_subset_iff.mpr
      (mem_sdiff.mpr ⟨di,fun e => ik (E3130.mono d xk e)⟩))
  simpa [ne] using card_le_card sub
