import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeDividersInPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeVoterDescent
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeVoterPrefix
import AFTD.Kb.GameTheoryEconomics.EpmmsFirstFailingExtension
import AFTD.Kb.GameTheoryEconomics.EpmmsUpperRecutSystem
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoDividersInPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Supp
import AFTD.Kb.Tcs.Wt

/-!
# epmms_three_active_dividers

Topic: fair_division   Node: 00f8f66f3ea6

Provenance: helper lemma. OP-3130, arXiv:2612.06515, Section 6 and Appendix A. Compare arXiv:2612.28336, Sections 3 and 4.2.

In a finite system of supported families failing Hall, assume upper redivision is available only for members of a designated set A. For every three voters in A, there is a peak of some family containing all three in its neighborhood.
-/

set_option maxHeartbeats 2000000
open E3130 Finset
namespace E3130.Local
variable {I B : Type} [DecidableEq I] [DecidableEq B]
structure system (d : B → Finset I) (v : I → B → ℝ) (C : Finset (Finset B)) (A : Finset I) : Prop where
  exists_family : C.Nonempty
  supported : ∀ P ∈ C, ∀ b ∈ P, (d b).Nonempty
  fails : ∀ P ∈ C, ¬ halls d P
  cut : ∀ P ∈ C, ∀ i ∈ A, ∀ F ⊆ P,
    (∀ a ∈ F, ∀ b ∈ P, b ∉ F → i ∉ d b → v i a ≤ v i b) →
      ∃ Q ∈ C, F ⊆ Q ∧ ∀ b ∈ Q, b ∉ F → i ∈ d b

omit [DecidableEq B] in
lemma redraw {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)}
    {A : Finset I} (g : system d v C A) {P : Finset B} (p : P ∈ C) (i : I) (ia : i ∈ A)
    (F : Finset B) (fp : F ⊆ P) (lo : lowerBlock (v i) P F) :
    ∃ Q ∈ C, F ⊆ Q ∧ ∀ b ∈ Q, b ∉ F → i ∈ d b :=
  g.cut P p i ia F fp (fun _ ha _ hb bf _ => lo _ ha _ hb bf)

variable {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)} {A : Finset I} {P : Finset B} {i j k : I}
lemma avoidPrefix (g : system d v C A) (ka : k ∈ A) (miss : avoided d C i j k) (p : P ∈ C)
    (meet : hits d P j) (L : Finset B) (lp : L ⊆ P) (lh : halls d L)
    (ll : lowerBlock (v k) P L) :
    ¬ hits d P i ∧ ∀ R ⊆ L, tightBlock d R → i ∉ nb d R := by
  obtain ⟨F,fp,lf,hf,lo,X,xf,xt,all⟩ := epmms_first_failing_extension d (v k) P
    (g.supported _ p) (g.fails _ p) L lp lh ll
  obtain ⟨Q,q,fq,w⟩ := E3130.Local.redraw g p k ka F fp lo
  obtain ⟨V,vp⟩ := has_peak d Q
  have up := adjoinTight vp (xf.trans fq) xt
  have kn := hitOfCut hf w V vp.1 (posgap vp (g.fails _ q))
  have jn := E3130.mono d (subset_union_left : X ⊆ X ∪ V) (all j meet)
  have kn' := E3130.mono d (subset_union_right : V ⊆ X ∪ V) kn
  constructor
  · intro hi
    exact miss Q q _ up (E3130.mono d subset_union_left (all i hi)) jn kn'
  intro R rl rt ir
  have h := adjoinTight up ((rl.trans lf).trans fq) rt
  exact miss Q q _ h (E3130.mono d subset_union_left ir)
    (E3130.mono d subset_union_right jn) (E3130.mono d subset_union_right kn')
lemma rotate {R : Finset B} (g : system d v C A) (ia : i ∈ A) (ka : k ∈ A) (miss : avoided d C i j k)
    (p : P ∈ C) (stage : tripleFrame d i j k P R) (t : ℝ) (top : ∀ b ∈ R, v k b ≤ t) :
    ∃ Y ∈ C, ∃ W, tripleFrame d j i k Y W ∧ ∀ b ∈ W, v k b < t := by
  classical
  obtain ⟨supp,meet,rp,rt,ri⟩ := stage
  let L := R ∪ P.filter fun b => v k b < t
  have rl : R ⊆ L := subset_union_left
  have lp : L ⊆ P := union_subset rp (filter_subset _ _)
  have lo : lowerBlock (v k) P L := by
    intro a ha b hb bn
    have le : t ≤ v k b := le_of_not_gt fun h => bn (mem_union_right _ (mem_filter.mpr ⟨hb,h⟩))
    rcases mem_union.mp ha with h|h
    · exact (top _ h).trans le
    exact (mem_filter.mp h).2.le.trans le
  obtain ⟨a,ha⟩ := rt.1
  have ir := incl ha (ri _ ha)
  have lh := fun h => (E3130.Local.avoidPrefix g ka miss p meet L lp h lo).2 R rl rt ir
  obtain ⟨Q,q,lq,new⟩ := E3130.Local.redraw g p k ka L lp lo
  obtain ⟨mq,avoid⟩ := inherited miss meet lp lh rl rt ir q lq new
  let D := Q.filter fun b => i ∉ d b
  have dq : D ⊆ Q := filter_subset _ _
  have fail := rejectedFails (E3130.Local.avoidPrefix g ka miss q mq ∅ (empty_subset _)
    (by intro X hx; simp [subset_empty.mp hx]) (by simp [lowerBlock])).1
  obtain ⟨F,fd,_,hf,low,W,wf,wt,_⟩ := epmms_first_failing_extension d (v i) D
    (fun b hb => g.supported _ q _ (dq hb)) fail ∅ (empty_subset _)
    (by intro X hx; simp [subset_empty.mp hx]) (by simp [lowerBlock])
  have fq := fd.trans dq
  obtain ⟨Y,y,fy,ny⟩ := g.cut Q q i ia F fq
    (fun a ha b hb bf bi => low _ ha _ (mem_filter.mpr ⟨hb,bi⟩) bf)
  have kw := avoid _ (wf.trans fq) wt
  have loc (b) (hb : b ∈ W) : j ∈ d b ∧ v k b < t := by
    have bi := (mem_filter.mp (fd (wf hb))).2
    have bk : k ∉ d b := fun h => kw (incl hb h)
    have bl : b ∈ L := by by_contra no; exact bk (new _ (fq (wf hb)) no)
    have br : b ∉ R := fun h => bi (ri b h)
    exact ⟨((supp _ (lp bl)).resolve_left bi).resolve_right bk,
      (mem_filter.mp ((mem_union.mp bl).resolve_left br)).2⟩
  refine ⟨Y,y,W,⟨?_,hitOfCut hf ny,wf.trans fy,wt,fun b hb => (loc b hb).1⟩,
    fun b hb => (loc b hb).2⟩
  intro b hb
  by_cases bf : b ∈ F
  · by_cases bl : b ∈ L
    · rcases supp _ (lp bl) with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      exact Or.inr (Or.inr h)
    exact Or.inr (Or.inr (new _ (fq bf) bl))
  exact Or.inr (Or.inl (ny b hb bf))

lemma baseFrame (g : system d v C A) (i j k : I) (ia : i ∈ A) (ja : j ∈ A) :
    ∃ Q ∈ C, ∃ R, tripleFrame d i j k Q R := by
  obtain ⟨Y,y⟩ := g.exists_family
  obtain ⟨X,x,_,all⟩ := E3130.Local.redraw g y i ia ∅ (empty_subset _) (by simp [lowerBlock])
  obtain ⟨F,fx,_,hf,lo,R,rf,rt,_⟩ := epmms_first_failing_extension d (v j) X
    (g.supported _ x) (g.fails _ x) ∅ (empty_subset _)
    (by intro A ha; simp [subset_empty.mp ha]) (by simp [lowerBlock])
  obtain ⟨Q,q,fq,w⟩ := E3130.Local.redraw g x j ja F fx lo
  refine ⟨Q,q,R,?_,hitOfCut hf w,rf.trans fq,rt,fun b hb => all _ (fx (rf hb)) (by simp)⟩
  intro b hb
  by_cases bf : b ∈ F
  · exact Or.inl (all _ (fx bf) (by simp))
  exact Or.inr (Or.inl (w b hb bf))
end E3130.Local
open E3130.Local

theorem epmms_three_active_dividers {I B : Type} [DecidableEq I] [DecidableEq B] [Fintype B]
    {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)}
    {A : Finset I} (g : E3130.Local.system d v C A) (i j k : I)
    (ia : i ∈ A) (ja : j ∈ A) (ka : k ∈ A) :
    ∃ Q ∈ C, ∃ V, peak d Q V ∧ {i,j,k} ⊆ nb d V := by
  classical
  by_contra bad
  have miss : avoided d C i j k := by
    intro P p U up hi hj hk
    exact bad ⟨P,p,U,up,insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))⟩
  let D := univ.filter fun b : B => ∃ P ∈ C, ∃ R, tripleFrame d i j k P R ∧
    b ∈ R ∧ ∀ a ∈ R, v k a ≤ v k b
  have dn : D.Nonempty := by
    obtain ⟨Q,q,R,st⟩ := E3130.Local.baseFrame g i j k ia ja
    obtain ⟨b,hb,top⟩ := exists_max_image R (v k) st.2.2.2.1.1
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,Q,q,R,st,hb,top⟩⟩
  obtain ⟨b,hb,mn⟩ := exists_min_image D (v k) dn
  obtain ⟨P,p,R,st,_,top⟩ := (mem_filter.mp hb).2
  obtain ⟨Y,y,W,fr,low⟩ := E3130.Local.rotate g ia ka miss p st _ top
  have miss' : avoided d C j i k := fun Q q V vp hj hi => miss Q q V vp hi hj
  obtain ⟨c,hc,mc⟩ := exists_max_image W (v k) fr.2.2.2.1.1
  obtain ⟨Z,z,H,sh,l⟩ := E3130.Local.rotate g ja ka miss' y fr _ mc
  obtain ⟨a,ha,ma⟩ := exists_max_image H (v k) sh.2.2.2.1.1
  have le := mn a (mem_filter.mpr ⟨mem_univ _,Z,z,H,sh,ha,ma⟩)
  exact (l a ha).not_ge ((low c hc).le.trans le)
