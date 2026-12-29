import AFTD.Prelude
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
# mixed_manna_first_step_positive

Topic: fair_division   Node: 36f35d8736ca

Provenance: helper lemma. OP-13, IN-3265. Completes the missing paired-point branch for the main question via the nonnegative-feasibility theorem.

In a common-sign supported three-agent price square with the prescribed pattern and strict pivot signs, suppose there is no efficient assignment improving 0 strictly over 00 and giving 1 at least its own utility at 11 and 2 at least its own utility at 00 while satisfying both leaf EF1 comparisons. Then all three own utilities are strictly positive at 01.
-/

namespace MannaHole
open MannaWindow MannaBoundary MannaCycle MannaSplit MixedManna MannaCrest MannaPayer Finset
variable {m : ℕ}

theorem upper (v : Profile m) (g c : Fin m) (A : Corners m)
    (h : cell v g c A) (pat : pattern v A)
    (r : fails v (A true true) 2 0) (s : fails v (A false true) 1 2)
    (E : Assignment m) (_e : inside v A E)
    (max : ∀ D, inside v A D → own v 0 D ≤ own v 0 E) :
    value v (A false false) 0 1 ≤ own v 0 E ∧
    own v 1 (A false false) + v 2 c < value v (A false false) 2 0 := by
  obtain ⟨R,r0,r1,r2⟩ := rotate v g c A h
  have eq := restore v g c A h
  have p := (MannaPayer.compare _ _ _ _ h _ _ _ _ s).1
  have q := (MannaPayer.compare _ _ _ _ h _ _ _ _ r).1
  have k := pat.1.1
  have z : value v (A true true) 1 2 ≤ own v 2 (A true true) := by
    apply sum_le_sum
    intro d hd
    simpa [(mem_filter.mp hd).2] using h.2.2.2.2 true true d 1
  have cc := h.2.2.2.2 true true c 2
  simp [h.2.2.1] at cc
  have rr : inside v A R := by
    simp only [inside,own,r0,r1,r2]
    simp [eq] at k p q ⊢
    exact ⟨k,p.le,by linarith only [q]⟩
  have mx := max R rr
  simp only [own,r0] at mx
  simp [own,eq] at mx z p q ⊢
  exact ⟨mx,by linarith only [z,p,q,cc]⟩

theorem nonneg (v : Profile m) (g c : Fin m) (A : Corners m)
    (h : cell v g c A) (pat : pattern v A)
    (E : Assignment m) (e : inside v A E) (f : fails v E 0 1)
    (max : ∀ D, inside v A D → own v 0 D ≤ own v 0 E)
    (u : value v (A false false) 0 1 ≤ own v 0 E)
    (w : own v 1 (A false false) + v 2 c < value v (A false false) 2 0) :
    0 ≤ own v 0 E := by
  by_contra! neg
  let X := allocation_bundle (A false false) 0
  let F := X.powerset.filter fun S => own v 0 E < own v 0 (A false false) - ∑ d ∈ S, v 0 d
  have all : X ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl X),?_⟩
    simpa only [X,own,value,sub_self] using neg
  obtain ⟨S,st,low⟩ := exists_min_image F Finset.card ⟨X,all⟩
  obtain ⟨ss,gain⟩ := mem_filter.mp st
  have sub : S ⊆ X := mem_powerset.mp ss
  have ne : S.Nonempty := by
    by_contra! n
    rw [n,sum_empty,sub_zero] at gain
    exact e.1.not_ge gain.le
  obtain ⟨d,ds⟩ := ne
  have last : own v 0 (A false false) - (∑ k ∈ S.erase d, v 0 k) ≤ own v 0 E := by
    by_contra! a
    exact (card_erase_lt_of_mem ds).not_ge (low _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),a⟩))
  have d0 := (mem_filter.mp (sub ds)).2
  have atom := MannaPayer.eraseFail v _ 0 1 pat.1 d
  simp [d0] at atom
  have twice := MannaGuards.twice v _ E (h.2.2.2.2 false false)
    0 1 2 (by decide) (by decide) (by decide) f
  have sm : own v 0 (A false false) - (∑ k ∈ S, v 0 k) < own v 1 (A false false) := by
    have z := e.2.2
    unfold own at *
    linarith only [u,atom,twice,z,last,sum_erase_add _ (v 0) ds]
  have bound : (∑ k ∈ X \ S, v 2 k) ≤ ∑ k ∈ X \ S, v 0 k := by
    apply sum_le_sum
    intro k hk
    simpa [(mem_filter.mp (mem_sdiff.mp hk).1).2] using h.2.2.2.2 false false k 2
  have z : v 2 c < ∑ d ∈ S, v 2 d := by
    unfold own value at w sm
    unfold X at *
    linarith only [w,bound,sm,sum_sdiff sub (f := v 2),sum_sdiff sub (f := v 0)]
  have fixed : S ⊆ allocation_bundle (A false true) 0 := by
    intro k hk
    have a := (mem_filter.mp (sub hk)).2
    have ng : k ≠ g := by rintro rfl; simp [h.2.1] at a
    have nc : k ≠ c := by rintro rfl; simp [h.2.2.1] at a
    exact mem_filter.mpr ⟨mem_univ _, (h.2.2.2.1 false true k ng nc).trans a⟩
  obtain ⟨D,r2,r0,r1⟩ := transfer v (A false true) 2 0 (by decide) S fixed
  have eq := restore v g c A h
  have better : own v 0 E < own v 0 D := by
    simpa [own,r0,eq] using gain
  refine better.not_ge (max D ⟨e.1.trans better,?_,?_⟩)
  · simp [own,r1 1 (by decide) (by decide),eq]
  simp [own,r2,eq]
  linarith

end MannaHole

open MannaWindow MannaBoundary MannaCycle MannaSplit MixedManna MannaCrest MannaHole Finset

theorem mixed_manna_first_step_positive (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (g c : Fin m) (A : Corners m) (hs : same v)
    (h : cell v g c A) (pg : 0 < v 2 g) (qc : v 2 c < 0) (pat : pattern v A)
    (none : ¬ ∃ D, paired v A D) :
    ∀ i, 0 < own v i (A false true) := by
  obtain ⟨r,s,_,ls,zx,E,_,e,f,max,bar,_⟩ :=
    mixed_manna_first_step_price_gap m v g c A hs h pg qc pat none
  obtain ⟨u,w⟩ := MannaHole.upper v g c A h pat r s E e max
  have nn := MannaHole.nonneg v g c A h pat E e f max u w
  have twice := MannaGuards.twice v _ E (h.2.2.2.2 false false)
    0 1 2 (by decide) (by decide) (by decide) f
  have y : 0 < own v 1 (A false false) := by
    linarith only [e.1,e.2.2,twice,nn]
  have l : 0 < own v 1 (A true true) := by
    have emp := bar ∅ (empty_subset _)
    rw [sum_empty] at emp
    exact emp.resolve_right (by linarith only [ls,y])
  have z : value v (A true true) 1 2 ≤ own v 2 (A true true) := by
    apply sum_le_sum
    intro d hd
    simpa [(mem_filter.mp hd).2] using h.2.2.2.2 true true d 1
  have eq := MannaPayer.restore v g c A h
  simp [own,eq] at z zx l ls
  intro i
  fin_cases i <;> simp [own,eq] <;> linarith only [z,zx,l,ls,pg]
