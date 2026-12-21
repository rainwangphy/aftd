import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeDividersInPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeVoterDescent
import AFTD.Kb.GameTheoryEconomics.EpmmsFirstFailingExtension
import AFTD.Kb.GameTheoryEconomics.EpmmsUpperRecutSystem
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoDividersInPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Wt

/-!
# epmms_peak_two_fewer_voters

Topic: fair_division   Node: 3bef20f15c7c

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515 Section 6. The cut operation follows arXiv:2612.28336, Section 3.

In a finite upper redivision system, let w be the largest size of a peak neighborhood. Suppose some peak with w voters excludes j, and whenever such a peak excludes j there is also another outsider. Then there is a peak with w voters excluding j and containing a deficient subfamily with at most w−2 voters.
-/

set_option maxHeartbeats 3000000
open E3130 Finset
namespace E3130.Drop
variable {I B : Type} [DecidableEq I] [DecidableEq B]
  {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)}
  {P Q R T L : Finset B} {i j : I} {w : ℕ}

def occurs (d : B → Finset I) (C : Finset (Finset B)) (j : I) (w : ℕ) (L : Finset B) :=
  ∃ P ∈ C, ∃ T, peak d P T ∧ (nb d T).card = w ∧ j ∉ nb d T ∧ T ⊆ L

def largest (d : B → Finset I) (C : Finset (Finset B)) (w : ℕ) :=
  ∀ P ∈ C, ∀ T, peak d P T → (nb d T).card ≤ w

lemma stays (mx : largest d C w) (q : Q ∈ C)
    {S : Finset I} (sn : j ∉ S) (sw : S.card = w)
    (cut : ∀ b ∈ Q, b ∉ L → j ∈ d b)
    {V : Finset B} (vp : peak d Q V) (sv : S ⊆ nb d V) : occurs d C j w L := by
  have eq := eq_of_subset_of_card_le sv ((mx Q q V vp).trans_eq sw.symm)
  have jv : j ∉ nb d V := eq ▸ sn
  refine ⟨Q,q,V,vp,eq ▸ sw,jv,?_⟩
  intro b hb
  by_contra no
  exact jv (incl hb (cut b (vp.1 hb) no))

lemma parts (g : recuts d v C) (mx : largest d C w) (p : P ∈ C)
    (pt : peak d P T) (tw : (nb d T).card = w) (tj : j ∉ nb d T)
    {z : B} (zt : z ∈ T) (tl : T.erase z ⊆ L)
    (lo : lowerBlock (v j) P (P ∩ L))
    (absent : ¬ occurs d C j w L) : ∃ K ⊆ T.erase z, peak d P K := by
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
    refine ⟨P,p,T,pt,tw,tj,?_⟩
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
  obtain ⟨Q,q,lq,new⟩ := redraw g p j _ inter_subset_left lo
  obtain ⟨U,up⟩ := has_peak d Q
  have atp : peak d (P ∩ L) A := by
    refine ⟨subset_inter ap tl,fun X hx => ?_⟩
    have s := small X (hx.trans inter_subset_left) (fun h => zl (mem_inter.mp (hx h)).2)
    have e := ae.2
    omega
  have vp := peakAlong up lq atp
  apply absent
  exact stays mx q tj tw (fun b hb nb => new b hb (fun a => nb (mem_inter.mp a).2))
    vp (ae.1.symm ▸ E3130.mono d (subset_union_left : A ⊆ A ∪ U))

lemma cross (g : recuts d v C) (mx : largest d C w) (q : Q ∈ C)
    (rt : tightBlock d R) (rq : R ⊆ Q) (rl : R ⊆ L) (hi : hits d Q i)
    (sw : (insert i (nb d R)).card = w) (js : j ∉ insert i (nb d R))
    (lo : lowerBlock (v j) Q (Q ∩ L)) : occurs d C j w L := by
  have rql : R ⊆ Q ∩ L := subset_inter rq rl
  by_cases hall : halls d (Q ∩ L)
  · obtain ⟨F,fq,lf,hf,fl,W,wf,wt,all⟩ := epmms_first_failing_extension d (v j) Q
      (g.supported Q q) (g.fails Q q) (Q ∩ L) inter_subset_left hall lo
    have iw := all _ hi
    obtain ⟨Y,y,fy,n⟩ := redraw g q j F fq fl
    obtain ⟨U,up⟩ := has_peak d Y
    have jn := hitOfCut hf n U up.1 (posgap up (g.fails Y y))
    have vp := adjoinTight (adjoinTight up (wf.trans fy) wt) (rql.trans (lf.trans fy)) rt
    have sb : insert j (insert i (nb d R)) ⊆ nb d (R ∪ (W ∪ U)) :=
      insert_subset (E3130.mono d (subset_union_right.trans subset_union_right) jn)
        (insert_subset (E3130.mono d (subset_union_left.trans subset_union_right) iw)
          (E3130.mono d subset_union_left))
    have lt := (card_le_card sb).trans (mx Y y _ vp)
    rw [card_insert_of_notMem js,sw] at lt
    omega
  obtain ⟨X,xp⟩ := has_peak d (Q ∩ L)
  have ix := hi _ (xp.1.trans inter_subset_left) (posgap xp hall)
  obtain ⟨Y,y,ly,n⟩ := redraw g q j _ inter_subset_left lo
  obtain ⟨U,up⟩ := has_peak d Y
  have vp := adjoinTight (peakAlong up ly xp) (rql.trans ly) rt
  exact stays mx y js sw (fun b hb bn => n b hb (fun a => bn (mem_inter.mp a).2))
    vp (insert_subset (E3130.mono d (subset_union_left.trans subset_union_right) ix)
      (E3130.mono d subset_union_left))



lemma finish (g : recuts d v C) (mx : largest d C w) (p : P ∈ C)
    (pt : peak d P T) (tw : (nb d T).card = w) (tj : j ∉ nb d T)
    (ni : i ∉ nb d T) (ij : i ≠ j)
    {K : Finset B} (kp : peak d P K) (kt : K ⊂ T) (kl : K ⊆ L)
    (lo : ∀ Q, lowerBlock (v j) Q (Q ∩ L)) (absent : ¬ occurs d C j w L) :
    ∃ X ⊆ T, 0 < gap d X ∧ (nb d X).card + 2 ≤ w := by
  by_contra! large
  have kg := posgap kp (g.fails _ p)
  have eq : (nb d K).card + 1 = w := by
    have lt := card_lt_card kt
    have ga := kp.2 _ pt.1
    have lb := large K kt.1 kg
    unfold gap at ga
    omega
  have hit (X) (hx : X ⊆ P) (good : 0 < gap d X) : nb d K ⊆ nb d X := by
    have sg := supergap d K X
    have ub := kp.2 _ (union_subset kp.1 hx)
    have gt : 0 < gap d (K ∩ X) := by omega
    have lb := large _ (inter_subset_left.trans kt.1) gt
    have same := eq_of_subset_of_card_le
      (E3130.mono d (inter_subset_left : K ∩ X ⊆ K)) (by omega)
    exact (subset_of_eq same.symm).trans (E3130.mono d inter_subset_right)
  let D := P.filter fun b => i ∉ d b
  have dp : D ⊆ P := filter_subset _ _
  have fail : ¬ halls d D := by
    intro h
    have td : T ⊆ D := by
      intro b hb
      exact mem_filter.mpr ⟨pt.1 hb,fun ib => ni (incl hb ib)⟩
    exact (posgap pt (g.fails _ p)).not_ge (nonpos h td)
  obtain ⟨F,fd,_,hf,fl,R,rf,rt,all⟩ := epmms_first_failing_extension d (v i) D
    (fun b hb => g.supported _ p b (dp hb)) fail ∅ (empty_subset _)
    (by intro A ha; simp [subset_empty.mp ha]) (by simp [lowerBlock])
  have nr : i ∉ nb d R := by
    intro hr
    obtain ⟨b,hb,ib⟩ := mem_biUnion.mp hr
    exact (mem_filter.mp (fd (rf hb))).2 ib
  have fp := fd.trans dp
  obtain ⟨Q,q,fq,new⟩ := g.cut P p i F fp
    (fun a ha b hb bf ib => fl _ ha _ (mem_filter.mpr ⟨hb,ib⟩) bf)
  have meet := hitOfCut hf new
  have kr : nb d K ⊆ nb d R := by
    intro a ha
    exact all a (fun X hx gt => hit X (hx.trans dp) gt ha)
  have same : nb d K = nb d R := by
    obtain ⟨U,up⟩ := has_peak d Q
    have vp := adjoinTight up (rf.trans fq) rt
    have iv := meet U up.1 (posgap up (g.fails _ q))
    have sub : insert i (nb d R) ⊆ nb d (R ∪ U) :=
      insert_subset (E3130.mono d subset_union_right iv) (E3130.mono d subset_union_left)
    have le := (card_le_card sub).trans (mx Q q _ vp)
    rw [card_insert_of_notMem nr] at le
    exact eq_of_subset_of_card_le kr (by omega)
  have rk : R ⊆ K := by
    have le := kp.2 (K ∪ R) (union_subset kp.1 (rf.trans fp))
    unfold gap at le
    rw [nb_union,← same,union_idempotent] at le
    have eq' := eq_of_subset_of_card_le (subset_union_left : K ⊆ K ∪ R) (by omega)
    exact subset_union_right.trans (subset_of_eq eq'.symm)
  apply absent
  apply cross g mx q rt (rf.trans fq) (rk.trans kl) meet _ _ (lo Q)
  · rw [card_insert_of_notMem nr,← same,eq]
  intro jn
  rw [← same] at jn
  exact tj (E3130.mono d kt.1 ((mem_insert.mp jn).resolve_left ij.symm))

end E3130.Drop
open E3130.Drop

theorem epmms_peak_two_fewer_voters {I B : Type} [DecidableEq I] [DecidableEq B] [Fintype B]
    {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)}
    (g : recuts d v C) (w : ℕ) (j : I)
    (mx : ∀ P ∈ C, ∀ T, peak d P T → (nb d T).card ≤ w)
    (init : ∃ P ∈ C, ∃ T, peak d P T ∧ (nb d T).card = w ∧ j ∉ nb d T)
    (other : ∀ P ∈ C, ∀ T, peak d P T → (nb d T).card = w → j ∉ nb d T →
      ∃ i, i ∉ nb d T ∧ i ≠ j) :
    ∃ P ∈ C, ∃ T, peak d P T ∧ (nb d T).card = w ∧ j ∉ nb d T ∧
      ∃ X ⊆ T, 0 < gap d X ∧ (nb d X).card + 2 ≤ w := by
  classical
  let H := univ.filter fun L : Finset B => occurs d C j w L ∧ lowerBlock (v j) univ L
  have hn : H.Nonempty := by
    obtain ⟨P,p,T,pt,tw,tj⟩ := init
    exact ⟨univ,mem_filter.mpr ⟨mem_univ _,⟨P,p,T,pt,tw,tj,subset_univ _⟩,
      fun _ _ b _ no => (no (mem_univ b)).elim⟩⟩
  obtain ⟨L,hl,least⟩ := exists_min_image H Finset.card hn
  obtain ⟨⟨P,p,T,pt,tw,tj,tl⟩,low⟩ := (mem_filter.mp hl).2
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
  have absent : ¬ occurs d C j w (L.erase z) := by
    intro ocur
    have cut : lowerBlock (v j) univ (L.erase z) := by
      simpa using bound univ
    exact (card_erase_lt_of_mem zl).not_ge (least _ (mem_filter.mpr ⟨mem_univ _,ocur,cut⟩))
  have zt : z ∈ T := by
    by_contra no
    exact absent ⟨P,p,T,pt,tw,tj,fun b hb =>
      mem_erase.mpr ⟨fun e => no (e ▸ hb),tl hb⟩⟩
  obtain ⟨K,kt,kp⟩ := parts g mx p pt tw tj zt (erase_subset_erase z tl) (bound P) absent
  obtain ⟨i,ni,ij⟩ := other P p T pt tw tj
  have sub : K ⊂ T := Finset.ssubset_of_subset_of_ssubset kt (erase_ssubset zt)
  exact ⟨P,p,T,pt,tw,tj,finish g mx p pt tw tj ni ij kp sub
    (kt.trans (erase_subset_erase z tl)) bound absent⟩
