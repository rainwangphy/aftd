import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepPositive
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfPriceWindow
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceAlternative
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowLargeGood
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowLargeChore
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepPriceGap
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
# ef1_po_mixed_manna_three_of_last_pair

Topic: fair_division   Node: 7ddd3fa44713

Provenance: helper lemma. OP-13, IN-3265. Conditional reduction after excluding the nonnegative case. See the hypotheses in mixed_manna_minimal_extension and the highest paired level test 88455.

For any fixed number m of items assume MannaFinal.last m and MannaFinal.finish m. The former requires that for every residual square admitting no complete assignment with all own utilities nonnegative, at each efficient center maximum among assignments meeting the first floors with mutual EF1 on the leaves there exists such a point at that same height where 2 satisfies both outgoing comparisons. The latter requires that every leaf-minimal first step in every residual square either is already EF1 or extends to a fair efficient point with weak increases for both leaves, strict increase for a failing leaf and center at least at 10. Then every three-agent additive profile on m items admits an efficient EF1 assignment.
-/

namespace MannaFinal
open MannaWindow MannaBoundary MannaCycle MannaSplit MixedManna MannaCrest Finset
variable {m : ℕ}

def last (m : ℕ) : Prop :=
  ∀ (v : Profile m) (g c : Fin m) (A : Corners m), MannaBuyer.residual v g c A →
    (¬ ∃ D, ∀ i, 0 ≤ own v i D) →
    ∀ B, paired v A B → (∀ D, paired v A D → own v 2 D ≤ own v 2 B) →
      ∃ E, paired v A E ∧ own v 2 E = own v 2 B ∧ ∀ j, ¬ fails v E 2 j

def ready (v : Profile m) (A : Corners m) (B : Assignment m) : Prop :=
  efficient v B ∧ inside v A B ∧ ∀ i j, fails v B i j → j = 2

def finish (m : ℕ) : Prop :=
  ∀ (v : Profile m) (g c : Fin m) (A : Corners m), MannaBuyer.residual v g c A →
    ∀ B, ready v A B →
    (∀ D, ready v A D → own v 0 D ≤ own v 0 B → own v 1 D ≤ own v 1 B →
      own v 0 B ≤ own v 0 D ∧ own v 1 B ≤ own v 1 D) →
      fair v B ∨ ∃ C i, fails v B i 2 ∧ efficient v C ∧ fair v C ∧
        own v 0 B ≤ own v 0 C ∧ own v 1 B ≤ own v 1 C ∧ own v i B < own v i C ∧
        own v 2 (A true false) ≤ own v 2 C

theorem resolve (v : Profile m) (g c : Fin m) (A : Corners m) (hs : same v)
    (hc : cell v g c A) (pg : 0 < v 2 g) (qc : v 2 c < 0) (pat : pattern v A)
    (level : last m) (ext : finish m) : ∃ B, fair v B ∧ efficient v B := by
  have excluded : (MannaBuyer.residual v g c A → ∃ B, fair v B ∧ efficient v B) →
      ∃ B, fair v B ∧ efficient v B := by
    intro cont
    have enough (r : rescue v A) : ∃ B, fair v B ∧ efficient v B := by
      obtain ⟨B,f,e,_⟩ := r
      exact ⟨B,f,e⟩
    by_cases a : MannaCases.good v g A
    · obtain ⟨d,hd,p,xy,gain,keep,bal,tail⟩ := a
      exact enough (mixed_manna_price_window_large_good m v g c d A hc hd qc.le p _ _ _ rfl rfl rfl
        xy gain keep bal tail)
    by_cases b : MannaCases.chore v c A
    · obtain ⟨d,D,hd,debt,stay,cap0,cap1,cap2,low,tail⟩ := b
      exact enough (mixed_manna_price_window_large_chore m v g c d A hc hd pg.le _ _ _ D rfl rfl rfl
        debt stay cap0 cap1 cap2 low tail)
    by_cases u : MannaCases.aggregate v g c
    · exact enough (mixed_manna_price_window_small_residual m v g c A hc qc pat.1 u.1 u.2.1 u.2.2)
    by_cases w : MannaCases.threshold v g c A
    · obtain ⟨H,K,l,r,h,k,y⟩ := w
      exact enough (mixed_manna_price_window_small_items m v g c A hs hc pat.1 H K l r h k y)
    exact cont ⟨hs,hc,pg,qc,pat,a,b,u,w⟩
  apply excluded
  intro residual
  by_cases nn : ∃ D, ∀ i, 0 ≤ own v i D
  · obtain ⟨a,_,hf,hp⟩ := ef1_po_mixed_manna_nonnegative v nn
    refine ⟨a,?_,hp⟩
    intro i j
    by_cases hij : i = j
    · subst j
      exact Or.inl le_rfl
    rcases hf i j with e|⟨x,hx,he⟩
    · exact Or.inl e
    have hx' : x ∉ allocation_bundle a i :=
      fun hxi => hij ((mem_filter.mp hxi).2.symm.trans (mem_filter.mp hx).2)
    exact Or.inr ⟨x, mem_union_right _ hx, by rwa [erase_eq_of_notMem hx']⟩
  have ex : ∃ D, paired v A D := by
    by_contra no
    exact nn ⟨A false true,fun i => (mixed_manna_first_step_positive m v g c A hs hc pg qc pat no i).le⟩
  obtain ⟨B,b,hi⟩ := chooseMax (paired v A) (own v 2) ex
  obtain ⟨E,e,_,safe⟩ := level v g c A residual nn B b hi
  have r : ready v A E := by
    refine ⟨e.1,e.2.1,?_⟩
    intro i j a
    have ij : i ≠ j := by rintro rfl; exact lt_irrefl _ a.1
    have ni : i ≠ 2 := by rintro rfl; exact safe j a
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ij rfl).elim | exact (e.2.2.1 a).elim | exact (e.2.2.2 a).elim | exact (ni rfl).elim
  obtain ⟨L,l,min⟩ := chooseMax (ready v A) (fun D => -(own v 0 D + own v 1 D)) ⟨E,r⟩
  have ml (D) (d : ready v A D) (m0 : own v 0 D ≤ own v 0 L) (m1 : own v 1 D ≤ own v 1 L) :
      own v 0 L ≤ own v 0 D ∧ own v 1 L ≤ own v 1 D := by
    constructor <;> linarith only [min D d,m0,m1]
  rcases ext v g c A residual L l ml with fairL|⟨C,i,_,ce,cf,_⟩
  · exact ⟨L,fairL,l.1⟩
  exact ⟨C,cf,ce⟩
end MannaFinal

open MannaFinal MannaMesh MixedManna

theorem ef1_po_mixed_manna_three_of_last_pair (m : ℕ)
    (level : MannaFinal.last m) (ext : MannaFinal.finish m) (v : Fin 3 → Fin m → ℝ) :
    ∃ D, fair v D ∧ efficient v D := by
  let u := MannaUnify.clip v
  have done : ∃ D, fair u D ∧ efficient u D := by
    rcases mixed_manna_price_alternative m u with ⟨A,h,f⟩|⟨w,e,g,c,A,hw,h,pg,qc,p⟩
    · exact ⟨A,h,weightsEff _ _ f⟩
    by_contra hn
    exact pull_elusive u w e hw hn
      (MannaFinal.resolve _ g c A (pull_same u w e hw (MannaUnify.clip_sign v)) h pg qc p level ext)
  obtain ⟨D,h,p⟩ := done
  exact ⟨D,MannaUnify.lower v D h p⟩
