import AFTD.Prelude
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
# mixed_manna_first_step_gap

Topic: fair_division   Node: 91dc0cf22ec6

Provenance: helper lemma. OP-13, IN-3265. Reduction of mixed_manna_first_step using the supported initial square and actual EF1 failures. Experiments 88075, 88076 and 88093.

Under the same common-sign supported price-square pattern and strict pivot signs, assume no first step. Let F mean the strict first-step floor for 0 and weak floors for 1 and 2. Call efficient assignments in F paired if the two leaf comparisons are EF1. Either there are no paired assignments and every efficient assignment in F fails from 0 to 1, or there is a highest center level among paired assignments, a strictly higher efficient point in F, and every paired assignment at that highest paired level has an outgoing center failure. In this latter case all higher efficient assignments in F fail in the same ordered leaf direction. In both cases there is no reverse failure even among arbitrary assignments at those higher center levels (at the center floor or higher in the first case) that give the reverse source at least its weak leaf floor, without a constraint on the other leaf.
-/

namespace MannaCrest
open MannaWindow MannaBoundary MannaCycle MannaSplit MixedManna
variable {m : ℕ}

def paired (v : Profile m) (A : Corners m) (D : Assignment m) : Prop :=
  efficient v D ∧ inside v A D ∧ ¬ fails v D 0 1 ∧ ¬ fails v D 1 0

def oneWay (v : Profile m) (A : Corners m) (t : ℝ) (i k : Fin 3) : Prop :=
  (∀ D, efficient v D → inside v A D → t < own v 2 D → fails v D i k) ∧
  ∀ D, own v 2 (A false false) ≤ own v 2 D → t < own v 2 D →
    (if k = 0 then own v 0 (A false false) else own v 1 (A true true)) ≤ own v k D →
    ¬ fails v D k i

theorem pin (v : Profile m) (A : Corners m) (hs : same v) (t : ℝ)
    (ne : ∃ D, efficient v D ∧ inside v A D ∧ t < own v 2 D)
    (no : ∀ D, paired v A D → own v 2 D ≤ t) :
    oneWay v A t 0 1 ∨ oneWay v A t 1 0 := by
  let R := fun D => efficient v D ∧ inside v A D ∧ t < own v 2 D
  obtain ⟨L,l,lo⟩ := chooseMax R (fun D => -own v 2 D) ne
  have lift (D) (d : R D) : above v A (own v 2 L) D :=
    ⟨d.1,d.2.1,neg_le_neg_iff.mp (lo D d)⟩
  have sides := MannaCrest.side v A hs (own v 2 L) ⟨L,lift L l⟩ (by
    rintro ⟨D,d,n,f⟩
    exact (l.2.2.trans_le d.2.2).not_ge (no D ⟨d.1,d.2.1,n,f⟩))
  have better (D) (d0 : own v 0 (A false false) < own v 0 D)
      (d1 : own v 1 (A true true) ≤ own v 1 D) (dh : own v 2 (A false false) ≤ own v 2 D) (d2 : t < own v 2 D) :
      ∃ E, R E ∧ ∀ i, own v i D ≤ own v i E := by
    obtain ⟨E,e,le⟩ := improve v D
    exact ⟨E,⟨e,⟨d0.trans_le (le 0),d1.trans (le 1),dh.trans (le 2)⟩,
      d2.trans_le (le 2)⟩,le⟩
  rcases sides with s|s
  · left
    refine ⟨fun D e d p => s D (lift D ⟨e,d,p⟩),?_⟩
    intro W hW tW w f
    obtain ⟨C,c,max⟩ := chooseMax R (own v 0) ne
    obtain ⟨D,d0,d1,d2⟩ := crossing v hs 0 1 2 (by decide) (by decide) (by decide)
      C W (s C (lift C c)) f
    obtain ⟨E,e,u⟩ := better D (c.2.1.1.trans d0) ((show own v 1 (A true true) ≤ own v 1 W from w).trans d1.le)
      ((le_min c.2.1.2.2 hW).trans d2) ((lt_min c.2.2 tW).trans_le d2)
    exact d0.not_ge ((u 0).trans (max E e))
  right
  refine ⟨fun D e d p => s D (lift D ⟨e,d,p⟩),?_⟩
  intro W hW tW w f
  obtain ⟨C,c,max⟩ := chooseMax R (own v 1) ne
  obtain ⟨D,d0,d1,d2⟩ := crossing v hs 0 1 2 (by decide) (by decide) (by decide)
    W C f (s C (lift C c))
  obtain ⟨E,e,u⟩ := better D ((show own v 0 (A false false) ≤ own v 0 W from w).trans_lt d0)
    (c.2.1.2.1.trans d1.le) ((le_min hW c.2.1.2.2).trans d2) ((lt_min tW c.2.2).trans_le d2)
  exact d1.not_ge ((u 1).trans (max E e))
end MannaCrest

open MannaCrest MannaWindow MannaBoundary MannaCycle MannaSplit MixedManna

theorem mixed_manna_first_step_gap (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (g c : Fin m) (A : Corners m) (hs : same v)
    (h : cell v g c A) (pg : 0 < v 2 g) (qc : v 2 c < 0) (pat : pattern v A)
    (no : ¬ MannaCrest.first v A) :
    ((¬ ∃ B, paired v A B) ∧ oneWay v A (own v 2 (A false false) - 1) 0 1) ∨
    (∃ B H, paired v A B ∧ efficient v H ∧ inside v A H ∧ own v 2 B < own v 2 H ∧
      (∀ D, paired v A D → own v 2 D ≤ own v 2 B) ∧
      (∀ D, paired v A D → own v 2 B ≤ own v 2 D → fails v D 2 0 ∨ fails v D 2 1) ∧
      (oneWay v A (own v 2 B) 0 1 ∨ oneWay v A (own v 2 B) 1 0)) := by
  obtain ⟨u,⟨H,po,f,hu⟩,cap,safe,_⟩ := mixed_manna_center_safe m v g c A hs h pg qc pat
  have bad (D) (d : paired v A D) : fails v D 2 0 ∨ fails v D 2 1 := by
    by_contra! n
    apply no
    refine ⟨D,d.1,d.2.1,?_⟩
    intro i j a
    have ij : i ≠ j := by rintro rfl; exact lt_irrefl _ a.1
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ij rfl).elim | exact (d.2.2.1 a).elim | exact (d.2.2.2 a).elim | exact (n.1 a).elim | exact (n.2 a).elim
  by_cases e : ∃ D, paired v A D
  · right
    obtain ⟨B,b,hi⟩ := chooseMax (paired v A) (own v 2) e
    have strict : own v 2 B < own v 2 H := by
      by_contra! k
      have r := safe B b.2.1 (hu.trans k)
      exact (bad B b).elim (r 0) (r 1)
    exact ⟨B,H,b,po,f,strict,hi,fun D d _ => bad D d,MannaCrest.pin v A hs _ ⟨H,po,f,strict⟩ hi⟩
  left
  refine ⟨e,?_⟩
  have lt : own v 2 (A false false) - 1 < own v 2 (A false false) := by linarith
  exact (MannaCrest.pin v A hs _ ⟨H,po,f,lt.trans_le f.2.2⟩ (fun D d => (e ⟨D,d⟩).elim)).resolve_right
    (fun g => g.2 _ le_rfl lt le_rfl pat.1)
