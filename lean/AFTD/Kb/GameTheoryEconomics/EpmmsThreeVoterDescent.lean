import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeVoterPrefix
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoDividersInPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsUpperRecutSystem
import AFTD.Kb.GameTheoryEconomics.EpmmsFirstFailingExtension
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.Tcs.Wt

/-!
# epmms_three_voter_descent

Topic: fair_division   Node: b3ee2853984a

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

Suppose a family supported by i,j,k has a tight block accepted throughout by i and every deficient set meets j. Unless a peak somewhere has all three voters as neighbors, there is such a family with i and j exchanged and a strictly lower maximum k-score of the tight block.
-/

set_option maxHeartbeats 2000000
open E3130 Finset
namespace E3130
variable {I B : Type} [DecidableEq I] [DecidableEq B]
  {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)} {P : Finset B}
  {i j k : I}
def tripleFrame (d : B → Finset I) (i j k : I) (P R : Finset B) :=
  (∀ b ∈ P, i ∈ d b ∨ j ∈ d b ∨ k ∈ d b) ∧ hits d P j ∧
  R ⊆ P ∧ tightBlock d R ∧ ∀ b ∈ R, i ∈ d b

lemma peakAlong {L U T : Finset B} (up : peak d P U) (lp : L ⊆ P) (tl : peak d L T) :
    peak d P (T ∪ U) := by
  refine ⟨union_subset (tl.1.trans lp) up.1,?_⟩
  intro X hx
  have s := supergap d T U
  have t := tl.2 (T ∩ U) (inter_subset_left.trans tl.1)
  have z := up.2 _ hx
  omega

lemma inherited {L Q R : Finset B} (miss : avoided d C i j k)
    (meet : hits d P j) (lp : L ⊆ P) (lh : ¬ halls d L)
    (rl : R ⊆ L) (rt : tightBlock d R) (ir : i ∈ nb d R)
    (q : Q ∈ C) (lq : L ⊆ Q) (new : ∀ b ∈ Q, b ∉ L → k ∈ d b) :
    hits d Q j ∧ ∀ W ⊆ Q, tightBlock d W → k ∉ nb d W := by
  obtain ⟨T,tl⟩ := has_peak d L
  have jt := meet _ (tl.1.trans lp) (posgap tl lh)
  obtain ⟨U,up⟩ := has_peak d Q
  have vp := adjoinTight (peakAlong up lq tl) (rl.trans lq) rt
  have iv := E3130.mono d (subset_union_left : R ⊆ R ∪ (T ∪ U)) ir
  have jv := E3130.mono d (subset_union_right : T ∪ U ⊆ R ∪ (T ∪ U))
    (E3130.mono d subset_union_left jt)
  have kv := miss _ q _ vp iv jv
  have vl : R ∪ (T ∪ U) ⊆ L := by
    intro b hb
    by_contra no
    exact kv (incl hb (new _ (vp.1 hb) no))
  constructor
  · intro X xq xg
    have s := supergap d X (R ∪ (T ∪ U))
    have t := vp.2 _ (union_subset xq vp.1)
    have h := meet (X ∩ (R ∪ (T ∪ U))) (inter_subset_right.trans (vl.trans lp)) (by omega)
    exact E3130.mono d inter_subset_left h
  intro W wq wt kw
  exact miss _ q _ (adjoinTight vp wq wt)
    (E3130.mono d subset_union_right iv) (E3130.mono d subset_union_right jv)
    (E3130.mono d subset_union_left kw)

lemma rejectedFails {j : I} (h : ¬ hits d P j) :
    ¬ halls d (P.filter fun b => j ∉ d b) := by
  intro hall
  apply h
  exact hitOfCut hall (fun b hb bf => by
    by_contra no
    exact bf (mem_filter.mpr ⟨hb,no⟩))
end E3130

theorem epmms_three_voter_descent {I B : Type} [DecidableEq I] [DecidableEq B]
    {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)} {P R : Finset B}
    {i j k : I} (g : recuts d v C) (miss : avoided d C i j k)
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
  have lh := (epmms_three_voter_prefix g miss p meet).2 L lp lo R rl rt ir
  obtain ⟨Q,q,lq,new⟩ := redraw g p k L lp lo
  obtain ⟨mq,avoid⟩ := inherited miss meet lp lh rl rt ir q lq new
  let D := Q.filter fun b => i ∉ d b
  have dq : D ⊆ Q := filter_subset _ _
  have fail := rejectedFails (epmms_three_voter_prefix g miss q mq).1
  obtain ⟨F,fd,_,hf,low,W,wf,wt,_⟩ := epmms_first_failing_extension d (v i) D
    (fun b hb => g.supported _ q _ (dq hb)) fail ∅ (empty_subset _)
    (by intro X hx; simp [subset_empty.mp hx]) (by simp [lowerBlock])
  have fq := fd.trans dq
  obtain ⟨Y,y,fy,ny⟩ := g.cut Q q i F fq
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
