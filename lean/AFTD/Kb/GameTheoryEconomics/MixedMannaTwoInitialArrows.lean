import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaComplaintPath
import AFTD.Kb.GameTheoryEconomics.MixedMannaQualifiedEndpoint
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimaxFrontier
import AFTD.Kb.GameTheoryEconomics.MixedMannaPrescribedAgentMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaLastPairedBarrier
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepTop
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaInitialIncoming
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs

/-!
# mixed_manna_two_initial_arrows

Topic: fair_division   Node: b1f3e77e9141

Provenance: helper lemma. IN-3334. Obstruction to a possible strengthening of mixed_manna_blocked_target in the OP-13 campaign, arXiv:1807.10684. Use the integer enumeration proof of mixed_manna_initial_incoming.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. There exist such three rows on five items with no allocation giving everyone nonnegative utility, and complete allocations X and Y. X is a stage for 2, with agent 2 receiving exactly its minimax share and failing EF1 toward 0. Every strict endpoint in the sense of MannaSweep.endpoint for that failure has a failure 1 toward 2. Y is a stage for 0, with agent 0 receiving exactly its minimax share and failing toward 1. Every strict endpoint for this second failure has a failure 2 toward 0.
-/

namespace MannaTwice
open Finset MixedManna MannaSplit MannaBoundary MannaGuarantee MannaSweep MannaLink
set_option maxHeartbeats 4800000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3000
abbrev I := Fin 3
abbrev G := Fin 5
abbrev Alloc := G → I
def u : I → G → ℤ :=
  ![![-6,-39,-4,1,5],![-1,-22,-333,2,336],![-1,-29,-26,4,2]]
noncomputable def v (i : I) (t : G) : ℝ := u i t
def A : Alloc := ![2,1,1,0,1]
def E : Alloc := ![1,1,0,0,0]
def W : Alloc := ![0,0,1,1,0]
def D : Alloc := ![2,1,0,1,1]
def A2 : Alloc := ![2,2,0,2,1]
def E2 : Alloc := ![2,1,2,1,1]
def W2 : Alloc := ![1,2,0,1,0]
def D2 : Alloc := ![2,1,0,2,1]

def pay (B : Alloc) (i j : I) := ∑ t ∈ allocation_bundle B j, u i t
def w (B : Alloc) (i : I) := pay B i i
def bad (B : Alloc) (i j : I) :=
  pay B i i < pay B i j ∧ ∀ t : G,
    pay B i i - (if B t = i then u i t else 0) <
    pay B i j - (if B t = j then u i t else 0)
def dom (B C : Alloc) := (∀ i, w C i ≤ w B i) ∧ ∃ i, w C i < w B i

def test (i j k : I) (X Y Z B : Alloc) :=
  (∃ l, w X i ≤ pay B i l) ∧
  (¬ dom B X) ∧
  (w X i ≤ w B i →
    (bad B j k → w B j < w X j) ∧ (bad B k j → w B k < w X k)) ∧
  (w X i < w B i →
    (bad B k j → w B k < w Y k) ∧
    (w Z k < w B k → w Y j ≤ w B j → w Y k ≤ w B k ∨ w Y j < w B j → bad B k i))

theorem check (B : Alloc) : (¬ ∀ i, 0 ≤ w B i) ∧
    test 2 0 1 A E W B ∧ test 0 1 2 A2 E2 W2 B := by
  have t : ∀ l r s x y : I, let C : Alloc := ![l,r,s,x,y];
      (¬ ∀ i, 0 ≤ w C i) ∧ test 2 0 1 A E W C ∧ test 0 1 2 A2 E2 W2 C := by
    unfold test dom bad
    decide +kernel
  have eq : B = ![B 0,B 1,B 2,B 3,B 4] := by funext x; fin_cases x <;> rfl
  rw [eq]
  exact t _ _ _ _ _

theorem cv (B : Alloc) (i j : I) : value v B i j = (pay B i j : ℝ) := by
  simp [value,v,pay]

theorem po (B : Alloc) : efficient v B ↔ ∀ C, ¬ dom C B := by
  simp only [efficient,dom,w,cv,Int.cast_lt,Int.cast_le,not_exists]

theorem badOf (B : Alloc) (i j : I) (h : bad B i j) : fails v B i j := by
  refine ⟨by rw [cv,cv]; exact_mod_cast h.1,?_⟩
  intro t _
  rw [erase_value,erase_value,cv,cv]
  unfold v
  have z := h.2 t
  split_ifs at z ⊢ <;> exact_mod_cast z

theorem ok (B : Alloc) (i j : I) (h : fails v B i j) : bad B i j := by
  refine ⟨?_,?_⟩
  · have e := h.1
    rw [cv,cv] at e
    exact_mod_cast e
  intro t
  by_cases e : t ∈ allocation_bundle B i ∪ allocation_bundle B j
  · have z := h.2 t e
    rw [erase_value,erase_value,cv,cv] at z
    unfold v at z
    split_ifs at z ⊢ <;> exact_mod_cast z
  simp [allocation_bundle] at e
  have z := h.1
  rw [cv,cv] at z
  simp only [if_neg e.1,if_neg e.2,sub_zero]
  exact_mod_cast z



theorem sign : MannaCycle.same v := by
  let σ : G → Bool := ![false,false,false,true,true]
  have h : ∀ i x, if σ x then 0 ≤ u i x else u i x ≤ 0 := by
    unfold σ
    decide +kernel
  exact ⟨σ,fun i x => by simpa [v] using h i x⟩

theorem nonneg : ¬ ∃ B, ∀ i, 0 ≤ own v i B := by
  rintro ⟨B,h⟩
  exact (check B).1 (fun i => by simpa [own,cv,w] using h i)

theorem record (i j k : I) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (X Y Z R : Alloc) (h : ∀ B, test i j k X Y Z B)
    (f : bad X i j) (a : w X i < w Y i)
    (c : bad Z k j) (d : w X i < w Z i) (r : ∀ l, pay R i l ≤ w X i) :
    eligible v i j k X ∧ covers v i (own v i X) ∧ fails v X i j ∧
      ∀ B, endpoint v i j k X B → fails v B k i := by
  have cov : covers v i (own v i X) := by
    intro B
    obtain ⟨l,g⟩ := (h B).1
    exact ⟨l,by simpa [own,cv,w] using g⟩
  have eff := (po X).mpr (fun B => (h B).2.1)
  have l (B : Alloc) (g : own v i X ≤ own v i B) :=
    (h B).2.2.1 (by simpa [own,cv,w] using g)
  have e : edge v i j k (own v i X) X := by
    refine ⟨⟨le_rfl,?_,?_⟩,eff,?_⟩
    · intro B b g
      simpa [own,cv,w] using (l B b).1 (ok B _ _ g)
    · intro B b g
      simpa [own,cv,w] using (l B b).2 (ok B _ _ g)
    intro B b x y
    have all (z : I) : own v z X ≤ own v z B := by
      rcases MannaGuards.cover i j k z ij jk ki with p|p|p <;> subst z <;> assumption
    exact ⟨le_of_not_gt (fun gt => eff ⟨B,all,j,gt⟩),le_of_not_gt (fun gt => eff ⟨B,all,k,gt⟩)⟩
  refine ⟨⟨eff,e.1,⟨R,fun l => by simpa [own,cv,w] using r l⟩,
    MannaGuarantee.one ij jk ki e cov⟩,cov,badOf _ _ _ f,?_⟩
  intro B b
  have reg : region v i j k X Y := by
    refine ⟨by simpa [own,cv,w] using a,?_⟩
    intro C g u
    have z := (h C).2.2.2 (by simpa [own,cv,w] using u)
    simpa [own,cv,w] using z.1 (ok C _ _ g)
  have y := b.1.2 Z (badOf _ _ _ c) (by simpa [own,cv,w] using d)
  have m := b.2.2 Y reg
  apply badOf
  have q := (h B).2.2.2 (by simpa [own,cv,w] using b.1.1)
  apply q.2 (by simpa [own,cv,w] using y) (by simpa [own,cv,w] using m.1)
  rcases m.1.eq_or_lt with e|e
  · exact Or.inl (by simpa [own,cv,w] using m.2 e.ge)
  exact Or.inr (by simpa [own,cv,w] using e)

end MannaTwice

open MannaTwice MannaLink MannaBoundary MannaSplit MannaGuarantee MannaSweep

theorem mixed_manna_two_initial_arrows :
    ∃ (u : Fin 3 → Fin 5 → ℝ) (X Y : Fin 5 → Fin 3),
      MannaCycle.same u ∧ (¬ ∃ C, ∀ i, 0 ≤ own u i C) ∧
      (eligible u 2 0 1 X ∧ covers u 2 (own u 2 X) ∧ fails u X 2 0 ∧
        ∀ B, endpoint u 2 0 1 X B → fails u B 1 2) ∧
      (eligible u 0 1 2 Y ∧ covers u 0 (own u 0 Y) ∧ fails u Y 0 1 ∧
        ∀ B, endpoint u 0 1 2 Y B → fails u B 2 0) := by
  refine ⟨v,A,A2,sign,nonneg,?_,?_⟩
  · apply record 2 0 1 (by decide) (by decide) (by decide) A E W D (fun B => (check B).2.1)
    all_goals try unfold bad
    all_goals decide +kernel
  · apply record 0 1 2 (by decide) (by decide) (by decide) A2 E2 W2 D2 (fun B => (check B).2.2)
    all_goals try unfold bad
    all_goals decide +kernel
