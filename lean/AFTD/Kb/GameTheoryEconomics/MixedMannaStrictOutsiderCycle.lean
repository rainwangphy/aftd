import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative

/-!
# mixed_manna_strict_outsider_cycle

Topic: fair_division   Node: 8aa7a99541ed

Provenance: original. Related work: OP-13, arXiv:1807.10684. Experiments 81224, 81225 and 81251 tested whether one strict outsider in a cyclic triple forces a simultaneous strict improvement.

An allocation assigns each item to exactly one agent. Write U_i(X) for the additive utility agent i gets from its own bundle in allocation X. A failure from i toward j in X means that i values its own bundle strictly below j’s bundle, and still does so for every item x belonging to either bundle after deleting x from whichever bundle contains it. For each Boolean joint there exist real additive values for three agents and five items, with items 0 and 1 nonnegative for every agent and items 2, 3 and 4 nonpositive for every agent, real thresholds q_0, q_1, q_2 and allocations A, B, C such that A has a failure 0 toward 1, B a failure 1 toward 2, and C a failure 2 toward 0. We have U_0(A) ≥ q_0, U_2(A) > q_2, U_1(B) ≥ q_1, U_0(B) ≥ q_0, U_2(C) ≥ q_2 and U_1(C) ≥ q_1. No allocation strictly exceeds all three thresholds at once. If joint is true, then for every complete allocation X of those five items (including all allocations other than A, B, C) and every ordered pair of agents i,j with a failure from i toward j in X, there is some agent l different from j with U_l(X) ≤ q_l. If joint is false, then U_0(A) > q_0.
-/

namespace MannaBadCycle
open Finset MixedManna MannaSplit
def u (t : Bool) : Fin 3 → Fin 5 → ℤ :=
  ![![0,0,if t then -3 else -4,-2,-1], ![2,4,-6,-1,0], ![7,18,-30,-8,-2]]
def levels (t : Bool) : Fin 3 → ℤ := ![if t then -3 else -4,0,-11]
def utility (t : Bool) (a : Fin 5 → Fin 3) (i : Fin 3) : ℤ :=
  ∑ g ∈ allocation_bundle a i, u t i g
def violation (t : Bool) (a : Fin 5 → Fin 3) (i j : Fin 3) : Prop :=
  utility t a i < ∑ g ∈ allocation_bundle a j, u t i g ∧
    ∀ x ∈ allocation_bundle a i ∪ allocation_bundle a j,
      (∑ y ∈ (allocation_bundle a i).erase x, u t i y) <
      ∑ y ∈ (allocation_bundle a j).erase x, u t i y
noncomputable def v (t : Bool) (i : Fin 3) (x : Fin 5) : ℝ := u t i x
noncomputable def q (t : Bool) (i : Fin 3) : ℝ := levels t i

theorem castU (t : Bool) (a : Fin 5 → Fin 3) (i : Fin 3) :
    value (v t) a i i = (utility t a i : ℝ) := by
  simp only [value,v,utility,Int.cast_sum]

theorem lift (t : Bool) (a : Fin 5 → Fin 3) (i j : Fin 3) :
    violation t a i j ↔ fails (v t) a i j := by
  simp only [violation,utility,fails,value,v,← Int.cast_sum,Int.cast_lt]

set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

theorem excludes : ∀ (t : Bool) (a b c d e : Fin 3), ∃ i, utility t ![a,b,c,d,e] i ≤ levels t i := by
  decide +kernel

theorem projected : ∀ a b c d e j : Fin 3,
    (∀ l, l ≠ j → levels true l < utility true ![a,b,c,d,e] l) →
      ∀ i, ¬ violation true ![a,b,c,d,e] i j := by
  unfold violation
  decide +kernel

theorem impossible (t : Bool) : ¬ ∃ a, ∀ i, q t i < value (v t) a i i := by
  rintro ⟨a,h⟩
  have ea : ![a 0,a 1,a 2,a 3,a 4] = a := by funext i; fin_cases i <;> rfl
  obtain ⟨i,hi⟩ := excludes t (a 0) (a 1) (a 2) (a 3) (a 4)
  rw [ea] at hi
  exact (h i).not_ge (by rw [castU,q]; exact_mod_cast hi)

theorem boundary : ∀ a i j, fails (v true) a i j →
    ¬ ∀ l, l ≠ j → q true l < value (v true) a l l := by
  intro a i j f p
  have ea : ![a 0,a 1,a 2,a 3,a 4] = a := by funext l; fin_cases l <;> rfl
  have h := projected (a 0) (a 1) (a 2) (a 3) (a 4) j
  rw [ea] at h
  apply h _ i ((lift _ _ _ _).mpr f)
  intro l ne
  simpa only [castU,q,Int.cast_lt] using p l ne

end MannaBadCycle
open MannaBadCycle MixedManna MannaSplit

theorem mixed_manna_strict_outsider_cycle :
    ∀ joint : Bool,
    ∃ (v : Fin 3 → Fin 5 → ℝ) (q : Fin 3 → ℝ) (A B C : Fin 5 → Fin 3),
      (∀ (i : Fin 3) (x : Fin 5), if x.val < 2 then 0 ≤ v i x else v i x ≤ 0) ∧
      MannaSplit.fails v A 0 1 ∧ q 0 ≤ MixedManna.value v A 0 0 ∧ q 2 < MixedManna.value v A 2 2 ∧
      MannaSplit.fails v B 1 2 ∧ q 1 ≤ MixedManna.value v B 1 1 ∧ q 0 ≤ MixedManna.value v B 0 0 ∧
      MannaSplit.fails v C 2 0 ∧ q 2 ≤ MixedManna.value v C 2 2 ∧ q 1 ≤ MixedManna.value v C 1 1 ∧
      (¬ ∃ X, ∀ i, q i < MixedManna.value v X i i) ∧
      (if joint then ∀ X i j, MannaSplit.fails v X i j →
          ¬ ∀ l, l ≠ j → q l < MixedManna.value v X l l
       else q 0 < MixedManna.value v A 0 0) := by
  intro t
  refine ⟨v t,q t,![2,2,2,0,0],![2,2,0,2,1],![1,1,1,2,2],?_,
    (MannaBadCycle.lift _ _ _ _).mp ?_,?_,?_,(MannaBadCycle.lift _ _ _ _).mp ?_,?_,?_,
    (MannaBadCycle.lift _ _ _ _).mp ?_,?_,?_,impossible t,?_⟩
  · intro i x
    cases t <;> fin_cases i <;> fin_cases x <;> norm_num [v,u]
  all_goals cases t
  all_goals first
    | exact MannaBadCycle.boundary
    | unfold violation; decide +kernel
    | simp only [Bool.false_eq_true,if_false,MannaBadCycle.castU,q,Int.cast_le,Int.cast_lt]; decide +kernel
