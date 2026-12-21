import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeVoterDescent
import AFTD.Kb.GameTheoryEconomics.EpmmsFirstFailingExtension
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsUpperRecutSystem
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeVoterPrefix
import AFTD.Kb.Tcs.F

/-!
# epmms_three_dividers_in_peak

Topic: fair_division   Node: 336cdd51a971

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

In any finite family admitting the upper redivision rule in which every member fails Hall, each three specified voters have a common peak neighborhood in some member. A peak means a subfamily of maximum deficiency in that member.
-/

set_option maxHeartbeats 2000000
open E3130 Finset
namespace E3130
variable {I B : Type} [DecidableEq I] [DecidableEq B]
  {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)} {P : Finset B}
  {i j k : I}
lemma baseFrame (g : recuts d v C) (i j k : I) :
    ∃ Q ∈ C, ∃ R, tripleFrame d i j k Q R := by
  obtain ⟨Y,y⟩ := g.exists_family
  obtain ⟨X,x,_,all⟩ := redraw g y i ∅ (empty_subset _) (by simp [lowerBlock])
  obtain ⟨F,fx,_,hf,lo,R,rf,rt,_⟩ := epmms_first_failing_extension d (v j) X
    (g.supported _ x) (g.fails _ x) ∅ (empty_subset _)
    (by intro A ha; simp [subset_empty.mp ha]) (by simp [lowerBlock])
  obtain ⟨Q,q,fq,w⟩ := redraw g x j F fx lo
  refine ⟨Q,q,R,?_,hitOfCut hf w,rf.trans fq,rt,fun b hb => all _ (fx (rf hb)) (by simp)⟩
  intro b hb
  by_cases bf : b ∈ F
  · exact Or.inl (all _ (fx bf) (by simp))
  exact Or.inr (Or.inl (w b hb bf))
end E3130

theorem epmms_three_dividers_in_peak {I B : Type} [DecidableEq I] [DecidableEq B] [Fintype B]
    {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)}
    (g : recuts d v C) (i j k : I) :
    ∃ Q ∈ C, ∃ V, peak d Q V ∧ {i,j,k} ⊆ nb d V := by
  classical
  by_contra bad
  have miss : avoided d C i j k := by
    intro P p U up hi hj hk
    exact bad ⟨P,p,U,up,insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))⟩
  let D := univ.filter fun b : B => ∃ P ∈ C, ∃ R, tripleFrame d i j k P R ∧
    b ∈ R ∧ ∀ a ∈ R, v k a ≤ v k b
  have dn : D.Nonempty := by
    obtain ⟨Q,q,R,st⟩ := baseFrame g i j k
    obtain ⟨b,hb,top⟩ := exists_max_image R (v k) st.2.2.2.1.1
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,Q,q,R,st,hb,top⟩⟩
  obtain ⟨b,hb,mn⟩ := exists_min_image D (v k) dn
  obtain ⟨P,p,R,st,_,top⟩ := (mem_filter.mp hb).2
  obtain ⟨Y,y,W,fr,low⟩ := epmms_three_voter_descent g miss p st _ top
  have miss' : avoided d C j i k := fun Q q V vp hj hi => miss Q q V vp hi hj
  obtain ⟨c,hc,mc⟩ := exists_max_image W (v k) fr.2.2.2.1.1
  obtain ⟨Z,z,H,sh,l⟩ := epmms_three_voter_descent g miss' y fr _ mc
  obtain ⟨a,ha,ma⟩ := exists_max_image H (v k) sh.2.2.2.1.1
  have le := mn a (mem_filter.mpr ⟨mem_univ _,Z,z,H,sh,ha,ma⟩)
  exact (l a ha).not_ge ((low c hc).le.trans le)
