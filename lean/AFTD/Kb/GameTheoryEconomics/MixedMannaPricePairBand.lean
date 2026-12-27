import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaEf1PairAtEveryFloor
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary

/-!
# mixed_manna_price_pair_band

Topic: fair_division   Node: 12004c29579a

Provenance: helper lemma. OP-13, arXiv:1807.10684. Helper for mixed_manna_window_payer, using mixed_manna_ef1_pair_at_every_floor and mixed_manna_opposite_violations.

Fix three additive real rows on m items with weakly common signs. In a complete assignment A every item goes to a maximizing agent and 0 strictly envies 1 even after every single deletion in the two bundles. There is a Pareto-efficient assignment B preserving at least the original utility of agent 2. Neither leaf 0 or 1 can improve while keeping the other at least as well off as in B and 2 at that floor. In B, agent 0 strictly beats its old utility and agent 1 strictly beats its own value for the old bundle of 0. Moreover each of 0 and 1 strictly beats every own utility it can attain in an assignment meeting the floor where its comparison toward the other fails EF1.
-/

set_option maxHeartbeats 2400000
namespace MannaBand
open Finset MixedManna MannaSplit
variable {m : ℕ}

theorem reverseAt (v : Fin 3 → Fin m → ℝ) (A : Assignment m)
    (top : ∀ t i, v i t ≤ v (A t) t) (bad : fails v A 0 1) :
    ∃ D, value v D 2 2 = value v A 2 2 ∧ value v D 1 1 = value v A 1 0 ∧ fails v D 1 0 := by
  let D := Equiv.swap (0 : Fin 3) 1 ∘ A
  have flip (i) : allocation_bundle D (Equiv.swap (0 : Fin 3) 1 i) =
      allocation_bundle A i := by ext x; simp [D,allocation_bundle]
  have e0 := flip 0
  have e1 := flip 1
  have e2 := flip 2
  rw [Equiv.swap_apply_left] at e0
  rw [Equiv.swap_apply_right] at e1
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at e2
  have x {S : Finset (Fin m)} (h : S ⊆ allocation_bundle A 0) :
      ∑ t ∈ S, v 1 t ≤ ∑ t ∈ S, v 0 t :=
    sum_le_sum fun t ht => by
      simpa only [(mem_filter.mp (h ht)).2] using top t 1
  have y {S : Finset (Fin m)} (h : S ⊆ allocation_bundle A 1) :
      ∑ t ∈ S, v 0 t ≤ ∑ t ∈ S, v 1 t :=
    sum_le_sum fun t ht => by
      simpa only [(mem_filter.mp (h ht)).2] using top t 0
  refine ⟨D,by simp only [value,e2],by simp only [value,e0],?_⟩
  simp only [fails,value,e0,e1]
  exact ⟨lt_of_le_of_lt (x (Subset.refl _)) (bad.1.trans_le (y (Subset.refl _))),
    fun t ht => lt_of_le_of_lt (x (erase_subset _ _))
      ((bad.2 t ht).trans_le (y (erase_subset _ _)))⟩

end MannaBand
open MannaBand MannaSplit MixedManna Finset

theorem mixed_manna_price_pair_band (m : ℕ) (v : Fin 3 → Fin m → ℝ) (A : Assignment m)
    (signs : MannaCycle.same v) (top : ∀ t i, v i t ≤ v (A t) t)
    (bad : fails v A 0 1) :
    ∃ B, MannaFloor.front v (value v A 2 2) B ∧
      value v A 0 0 < value v B 0 0 ∧ value v A 1 0 < value v B 1 1 ∧
      (∀ C, value v A 2 2 ≤ value v C 2 2 → fails v C 0 1 → value v C 0 0 < value v B 0 0) ∧
      (∀ C, value v A 2 2 ≤ value v C 2 2 → fails v C 1 0 → value v C 1 1 < value v B 1 1) := by
  classical
  obtain ⟨D,d2,d1,db⟩ := reverseAt v A top bad
  let S := univ.filter fun C : Assignment m =>
    value v A 2 2 ≤ value v C 2 2 ∧ fails v C 0 1
  let T := univ.filter fun C : Assignment m =>
    value v A 2 2 ≤ value v C 2 2 ∧ fails v C 1 0
  have sa : A ∈ S := mem_filter.mpr ⟨mem_univ _,le_rfl,bad⟩
  have td : D ∈ T := mem_filter.mpr ⟨mem_univ _,d2.ge,db⟩
  obtain ⟨L,hl,lo⟩ := exists_max_image S (fun C => value v C 0 0) ⟨A,sa⟩
  obtain ⟨R,hr,ro⟩ := exists_max_image T (fun C => value v C 1 1) ⟨D,td⟩
  obtain ⟨l,lf⟩ := (mem_filter.mp hl).2
  obtain ⟨r,rf⟩ := (mem_filter.mp hr).2
  obtain ⟨σ,hσ⟩ := signs
  obtain ⟨C,h0,h1,h2⟩ := mixed_manna_opposite_violations m v σ L R (hσ 0) (hσ 1) lf rf
  obtain ⟨B,hb,b0,b1⟩ := MannaFloor.reach v (value v A 2 2) C ((le_min l r).trans h2)
  have g0 := h0.trans_le b0
  have g1 := h1.trans_le b1
  refine ⟨B,hb,lt_of_le_of_lt (lo A sa) g0,?_,?_,?_⟩
  · rw [← d1]
    exact lt_of_le_of_lt (ro D td) g1
  · exact fun X h f => lt_of_le_of_lt (lo X (mem_filter.mpr ⟨mem_univ _,h,f⟩)) g0
  exact fun X h f => lt_of_le_of_lt (ro X (mem_filter.mpr ⟨mem_univ _,h,f⟩)) g1
