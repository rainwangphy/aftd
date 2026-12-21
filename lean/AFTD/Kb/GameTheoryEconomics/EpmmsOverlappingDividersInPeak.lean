import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeDividersInPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeVoterDescent
import AFTD.Kb.GameTheoryEconomics.EpmmsFirstFailingExtension
import AFTD.Kb.GameTheoryEconomics.EpmmsUpperRecutSystem
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoDividersInPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.C

/-!
# epmms_overlapping_dividers_in_peak

Topic: fair_division   Node: 2a6b0ec15d37

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Generalizes the three-divider rotation prompted by arXiv:2612.28336, Section 3.

Let a nonempty system of supported finite families with no Hall solution admit upper redivision. For a set S of voters and a voter e, suppose every object approved by some member of S other than e is rejected by at most two members of S. Then some family has a peak whose neighborhood contains S. A peak maximizes Hall deficiency within the family.
-/

set_option maxHeartbeats 2500000
open E3130 Finset
namespace E3130.Overlap
variable {I B : Type} [DecidableEq I] [DecidableEq B]
  {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)}
  {P Q R L : Finset B} {S : Finset I} {e j k : I}

def backed (d : B → Finset I) (S : Finset I) (e : I) (b : B) :=
  ∃ a ∈ S, a ≠ e ∧ a ∈ d b

def dense (d : B → Finset I) (S : Finset I) (e : I) :=
  ∀ b, backed d S e b → (S \ d b).card ≤ 2

def missing (d : B → Finset I) (C : Finset (Finset B)) (S : Finset I) :=
  ∀ P ∈ C, ∀ U, peak d P U → ¬ S ⊆ nb d U

structure frame (d : B → Finset I) (S : Finset I) (e k j : I)
    (P R : Finset B) : Prop where
  js : j ∈ S
  je : j ≠ e
  ks : k ∈ S
  kj : k ≠ j
  support : ∀ b ∈ P, backed d S e b ∨ k ∈ d b
  meet : hits d P j
  sub : R ⊆ P
  tight : tightBlock d R
  common : ∀ b ∈ R, ∀ a ∈ S, a ≠ j → a ≠ k → a ∈ d b

omit [DecidableEq B] in
lemma agrees (h : dense d S e) (js : j ∈ S) (ks : k ∈ S) (kj : k ≠ j)
    {b : B} (sb : backed d S e b) (no : j ∉ d b) (nk : k ∉ d b) :
    ∀ a ∈ S, a ≠ j → a ≠ k → a ∈ d b := by
  have eq : ({j,k} : Finset I) = S \ d b := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_sdiff.mpr ⟨js,no⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ks,nk⟩))
    simpa [kj.symm] using h b sb
  intro a sa aj ak
  by_contra na
  have h' : a ∈ S \ d b := mem_sdiff.mpr ⟨sa,na⟩
  rw [← eq] at h'
  exact ak (mem_singleton.mp ((mem_insert.mp h').resolve_left aj))

lemma avoidCut (g : recuts d v C) (miss : missing d C S)
    (p : P ∈ C) (k : I) (lp : L ⊆ P) (lh : halls d L) (ll : lowerBlock (v k) P L)
    (extra : ∀ a ∈ S, a ≠ k → hits d P a ∨ ∃ R ⊆ L, tightBlock d R ∧ a ∈ nb d R) :
    False := by
  classical
  obtain ⟨F,fp,lf,hf,lo,X,xf,xt,all⟩ := epmms_first_failing_extension d (v k) P
    (g.supported _ p) (g.fails _ p) L lp lh ll
  obtain ⟨Q,q,fq,w⟩ := redraw g p k F fp lo
  obtain ⟨U,up⟩ := has_peak d Q
  have hu := adjoinTight up (xf.trans fq) xt
  have kn := hitOfCut hf w U up.1 (posgap up (g.fails _ q))
  obtain ⟨V,vp,mx⟩ : ∃ V, peak d Q V ∧ ∀ T, peak d Q T → T ⊆ V := by
    let Z := Q.powerset.filter (peak d Q)
    obtain ⟨V,hv,mx⟩ := exists_max_image Z Finset.card
      ⟨U,mem_filter.mpr ⟨mem_powerset.mpr up.1,up⟩⟩
    have vp := (mem_filter.mp hv).2
    refine ⟨V,vp,fun T ht => ?_⟩
    have uv := peakAlong vp (Subset.refl Q) ht
    have eq := eq_of_subset_of_card_le (subset_union_right : V ⊆ T ∪ V)
      (mx _ (mem_filter.mpr ⟨mem_powerset.mpr uv.1,uv⟩))
    exact subset_union_left.trans (subset_of_eq eq.symm)
  apply miss Q q V vp
  intro a ha
  by_cases ak : a = k
  · subst a
    exact E3130.mono d (mx _ up) kn
  rcases extra a ha ak with h|⟨R,rl,rt,ar⟩
  · exact E3130.mono d (subset_union_left.trans (mx _ hu)) (all a h)
  exact E3130.mono d (subset_union_left.trans (mx _ (adjoinTight up
    (rl.trans (lf.trans fq)) rt))) ar

lemma someMisses (g : recuts d v C) (miss : missing d C S)
    (p : P ∈ C) (e : I) : ∃ j ∈ S, j ≠ e ∧ ¬ hits d P j := by
  by_contra! h
  exact avoidCut g miss p e (empty_subset _) (by intro A ha; simp [subset_empty.mp ha])
    (by simp [lowerBlock]) fun a ha ne => Or.inl (h a ha ne)

lemma startAt (g : recuts d v C) (miss : missing d C S) (h : dense d S e)
    (p : P ∈ C) (sp : ∀ b ∈ P, backed d S e b)
    (js : j ∈ S) (je : j ≠ e) (nj : ¬ hits d P j) :
    ∃ k, (∀ a ∈ S, a ≠ j → hits d P a → k ≠ a) ∧
      ∃ Q ∈ C, ∃ R, frame d S e k j Q R := by
  let D := P.filter fun b => j ∉ d b
  have dp : D ⊆ P := filter_subset _ _
  obtain ⟨F,fd,_,hf,lo,R,rf,rt,all⟩ := epmms_first_failing_extension d (v j) D
    (fun _ hb => g.supported _ p _ (dp hb)) (rejectedFails nj) ∅ (empty_subset _)
    (by intro A ha; simp [subset_empty.mp ha]) (by simp [lowerBlock])
  have fp := fd.trans dp
  obtain ⟨Q,q,fq,cut⟩ := g.cut P p j F fp
    (fun a ha b hb bf nb => lo a ha b (mem_filter.mpr ⟨hb,nb⟩) bf)
  have meet := hitOfCut hf cut
  obtain ⟨U,up⟩ := has_peak d Q
  have tu := adjoinTight up (rf.trans fq) rt
  obtain ⟨k,ks,nk⟩ := not_subset.mp (miss _ q _ tu)
  have kj : k ≠ j := fun eq => nk (eq.symm ▸ E3130.mono d
    (subset_union_right : U ⊆ R ∪ U) (meet U up.1 (posgap up (g.fails _ q))))
  have knr : k ∉ nb d R := fun ok => nk (E3130.mono d subset_union_left ok)
  refine ⟨k,?_,Q,q,R,js,je,ks,kj,?_,meet,rf.trans fq,rt,?_⟩
  · intro a _ _ ha eq
    subst a
    exact knr (all k (fun X hx => ha X (hx.trans dp)))
  · intro b hb
    by_cases bf : b ∈ F
    · exact .inl (sp b (fp bf))
    exact .inl ⟨j,js,je,cut b hb bf⟩
  intro b hb
  exact agrees h js ks kj (sp b (fp (rf hb))) (mem_filter.mp (fd (rf hb))).2
    (fun ok => knr (incl hb ok))



def present (d : B → Finset I) (C : Finset (Finset B)) (S : Finset I) (e k : I) :=
  ∃ j, ∃ P ∈ C, ∃ R, frame d S e k j P R

lemma pin (g : recuts d v C) (miss : missing d C S) (p : P ∈ C)
    (st : frame d S e k j P R) (lp : L ⊆ P) (rl : R ⊆ L) (lo : lowerBlock (v k) P L)
    (q : Q ∈ C) (lq : L ⊆ Q) (cut : ∀ b ∈ Q, b ∉ L → k ∈ d b) :
    hits d Q j ∧ ∀ W ⊆ Q, tightBlock d W → k ∉ nb d W := by
  obtain ⟨z,hz⟩ := st.tight.1
  have bad : ¬ halls d L := by
    intro hm
    apply avoidCut g miss p k lp hm lo
    intro a ha ak
    by_cases aj : a = j
    · exact .inl (aj.symm ▸ st.meet)
    exact .inr ⟨R,rl,st.tight,incl hz (st.common z hz a ha aj ak)⟩
  obtain ⟨T,tl⟩ := has_peak d L
  obtain ⟨U,up⟩ := has_peak d Q
  have vp := adjoinTight (peakAlong up lq tl) (rl.trans lq) st.tight
  let V := R ∪ (T ∪ U)
  have sub : S ⊆ insert k (nb d V) := by
    intro a ha
    by_cases ak : a = k
    · exact mem_insert.mpr (.inl ak)
    apply mem_insert_of_mem
    by_cases aj : a = j
    · subst a
      exact E3130.mono d (subset_union_left.trans subset_union_right)
        (st.meet T (tl.1.trans lp) (posgap tl bad))
    exact E3130.mono d subset_union_left (incl hz (st.common z hz a ha aj ak))
  have no (W) (wp : peak d Q W) (vw : V ⊆ W) (kw : k ∈ nb d W) : False :=
    miss Q q W wp (sub.trans (insert_subset kw (E3130.mono d vw)))
  have vl : V ⊆ L := by
    intro b hb
    by_contra notL
    exact no _ vp (Subset.refl _) (incl hb (cut b (vp.1 hb) notL))
  constructor
  · intro X xq xg
    have s := supergap d X V
    have t : gap d (X ∪ V) ≤ gap d V := vp.2 _ (union_subset xq vp.1)
    exact E3130.mono d inter_subset_left (st.meet (X ∩ V) (inter_subset_right.trans
      (vl.trans lp)) (by omega))
  intro W wq wt kw
  exact no _ (adjoinTight vp wq wt) subset_union_right (E3130.mono d subset_union_left kw)

lemma rotate (g : recuts d v C) (miss : missing d C S) (h : dense d S e)
    (priority : k = e ∨ ¬ present d C S e e)
    (p : P ∈ C) (st : frame d S e k j P R)
    (t : ℝ) (top : ∀ b ∈ R, v k b ≤ t) :
    ∃ a, ∃ Y ∈ C, ∃ W, frame d S e k a Y W ∧ ∀ b ∈ W, v k b < t := by
  classical
  let L := R ∪ P.filter fun b => v k b < t
  have rl : R ⊆ L := subset_union_left
  have lp : L ⊆ P := union_subset st.sub (filter_subset _ _)
  have ll : lowerBlock (v k) P L := by
    intro a ha b hb bn
    have le : t ≤ v k b := le_of_not_gt fun h => bn (mem_union_right _ (mem_filter.mpr ⟨hb,h⟩))
    rcases mem_union.mp ha with h|h
    · exact (top _ h).trans le
    exact (mem_filter.mp h).2.le.trans le
  obtain ⟨Q,q,lq,cut⟩ := redraw g p k L lp ll
  obtain ⟨mq,avoid⟩ := pin g miss p st lp rl ll q lq cut
  have sup (b) (hb : b ∈ Q) : backed d S e b ∨ k ∈ d b := by
    by_cases bl : b ∈ L
    · exact st.support b (lp bl)
    exact .inr (cut b hb bl)
  obtain ⟨a,as',ae,ak,nha⟩ : ∃ a ∈ S, a ≠ e ∧ a ≠ k ∧ ¬ hits d Q a := by
    by_contra! all
    obtain ⟨a,ha,ne,na⟩ := someMisses g miss q e
    have eq : a = k := by_contra fun ne' => na (all a ha ne ne')
    subst a
    have sq (b) (hb : b ∈ Q) : backed d S e b :=
      (sup b hb).elim id fun ib => ⟨k,ha,ne,ib⟩
    obtain ⟨l,low,Y,y,W,w⟩ := startAt g miss h q sq ha ne na
    have el : l = e := by
      by_contra no
      exact low l w.ks w.kj (all l w.ks no w.kj) rfl
    subst l
    exact (priority.resolve_left ne) ⟨k,Y,y,W,w⟩
  have aj : a ≠ j := by rintro rfl; contradiction
  let D := Q.filter fun b => a ∉ d b
  have dq : D ⊆ Q := filter_subset _ _
  obtain ⟨F,fd,_,hf,low,W,wf,wt,_⟩ := epmms_first_failing_extension d (v a) D
    (fun _ hb => g.supported _ q _ (dq hb)) (rejectedFails nha) ∅ (empty_subset _)
    (by intro X hx; simp [subset_empty.mp hx]) (by simp [lowerBlock])
  have fq := fd.trans dq
  obtain ⟨Y,y,fy,ny⟩ := g.cut Q q a F fq
    (fun b hb c hc cf ca => low b hb c (mem_filter.mpr ⟨hc,ca⟩) cf)
  have kw := avoid _ (wf.trans fq) wt
  have loc (b) (hb : b ∈ W) : a ∉ d b ∧ k ∉ d b ∧ backed d S e b ∧ v k b < t := by
    have ba := (mem_filter.mp (fd (wf hb))).2
    have bk : k ∉ d b := fun h => kw (incl hb h)
    have bl : b ∈ L := by by_contra no; exact bk (cut _ (fq (wf hb)) no)
    have br : b ∉ R := fun h => ba (st.common b h a as' aj ak)
    exact ⟨ba,bk,(sup b (fq (wf hb))).resolve_right bk,
      (mem_filter.mp ((mem_union.mp bl).resolve_left br)).2⟩
  refine ⟨a,Y,y,W,⟨as',ae,st.ks,ak.symm,?_,hitOfCut hf ny,wf.trans fy,wt,?_⟩,
    fun b hb => (loc b hb).2.2.2⟩
  · intro b hb
    by_cases bf : b ∈ F
    · exact sup b (fq bf)
    exact .inl ⟨a,as',ae,ny b hb bf⟩
  intro b hb
  obtain ⟨ba,bk,sb,_⟩ := loc b hb
  exact agrees h as' st.ks ak.symm sb ba bk

end E3130.Overlap
open E3130.Overlap

theorem epmms_overlapping_dividers_in_peak {I B : Type} [DecidableEq I] [DecidableEq B] [Fintype B]
    {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)}
    (g : recuts d v C) (S : Finset I) (e : I)
    (h : ∀ b, (∃ a ∈ S, a ≠ e ∧ a ∈ d b) → (S \ d b).card ≤ 2) :
    ∃ P ∈ C, ∃ U, peak d P U ∧ S ⊆ nb d U := by
  classical
  by_contra no
  have miss : missing d C S := fun P p U up sub => no ⟨P,p,U,up,sub⟩
  obtain ⟨Y,y⟩ := g.exists_family
  obtain ⟨i,si,ie,_⟩ := someMisses g miss y e
  obtain ⟨X,x,_,all⟩ := redraw g y i ∅ (empty_subset _) (by simp [lowerBlock])
  have sx (b) (hb : b ∈ X) : backed d S e b := ⟨i,si,ie,all b hb (by simp)⟩
  obtain ⟨j,js,je,nj⟩ := someMisses g miss x e
  obtain ⟨k,_,Z,z,W,w⟩ := startAt g miss h x sx js je nj
  obtain ⟨l,prio,ready⟩ : ∃ l, (l = e ∨ ¬ present d C S e e) ∧ present d C S e l := by
    by_cases ready : present d C S e e
    · exact ⟨e,.inl rfl,ready⟩
    exact ⟨k,.inr ready,j,Z,z,W,w⟩
  let D := univ.filter fun b : B => ∃ a, ∃ P ∈ C, ∃ R,
    frame d S e l a P R ∧ b ∈ R ∧ ∀ c ∈ R, v l c ≤ v l b
  obtain ⟨a,P,p,R,f⟩ := ready
  obtain ⟨b,hb,top⟩ := exists_max_image R (v l) f.tight.1
  have dn : D.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ _,a,P,p,R,f,hb,top⟩⟩
  obtain ⟨c,hc,low⟩ := exists_min_image D (v l) dn
  obtain ⟨r,Q,q,T,fr,_,high⟩ := (mem_filter.mp hc).2
  obtain ⟨s,U,u,A,fs,lt⟩ := rotate g miss h prio q fr _ high
  obtain ⟨b,hb,mx⟩ := exists_max_image A (v l) fs.tight.1
  exact (lt b hb).not_ge (low b (mem_filter.mpr ⟨mem_univ _,s,U,u,A,fs,hb,mx⟩))
