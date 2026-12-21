import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsUpperRecutSystem
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoDividersInPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsFirstFailingExtension
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.V

/-!
# epmms_three_voter_prefix

Topic: fair_division   Node: 5f2f413a41dd

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

Suppose every deficient subset meets j. If no peak anywhere has i,j,k as neighbors then i must be absent from the neighborhood of some deficient subset. Also any lower segment in k's order containing a tight block that meets i must itself fail Hall.
-/

set_option maxHeartbeats 2000000
open E3130 Finset
namespace E3130
variable {I B : Type} [DecidableEq I] [DecidableEq B]
  {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)} {P : Finset B}
  {i j k : I}
def avoided (d : B → Finset I) (C : Finset (Finset B)) (i j k : I) :=
  ∀ Q ∈ C, ∀ U, peak d Q U → i ∈ nb d U → j ∈ nb d U → k ∉ nb d U

lemma avoidPrefix (g : recuts d v C) (miss : avoided d C i j k) (p : P ∈ C)
    (meet : hits d P j) (L : Finset B) (lp : L ⊆ P) (lh : halls d L)
    (ll : lowerBlock (v k) P L) :
    ¬ hits d P i ∧ ∀ R ⊆ L, tightBlock d R → i ∉ nb d R := by
  obtain ⟨F,fp,lf,hf,lo,X,xf,xt,all⟩ := epmms_first_failing_extension d (v k) P
    (g.supported _ p) (g.fails _ p) L lp lh ll
  obtain ⟨Q,q,fq,w⟩ := redraw g p k F fp lo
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
end E3130

theorem epmms_three_voter_prefix {I B : Type} [DecidableEq I] [DecidableEq B]
    {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)} {P : Finset B}
    {i j k : I} (g : recuts d v C) (miss : avoided d C i j k) (p : P ∈ C)
    (meet : hits d P j) :
    ¬ hits d P i ∧ ∀ L ⊆ P, lowerBlock (v k) P L →
      ∀ R ⊆ L, tightBlock d R → i ∈ nb d R → ¬ halls d L := by
  constructor
  · exact (avoidPrefix g miss p meet ∅ (empty_subset _)
      (by intro X hx; simp [subset_empty.mp hx]) (by simp [lowerBlock])).1
  intro L lp ll R rl rt ir lh
  exact (avoidPrefix g miss p meet L lp lh ll).2 _ rl rt ir
