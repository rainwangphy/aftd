import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaNoReverseStages
import AFTD.Kb.GameTheoryEconomics.MixedMannaTwoInitialArrows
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
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs

/-!
# mixed_manna_initial_stage_triangle

Topic: fair_division   Node: a5994bc8a82d

Provenance: helper lemma. IN-3334, OP-13, arXiv:1807.10684. Obstruction to dropping maximality in mixed_manna_stage_triangle. Continue mixed_manna_two_initial_arrows using 91086, 91091 and 91093.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. There is a profile on six items with no allocation giving everyone nonnegative utility and three complete assignments X,Y,Z. For each of (i,j,k,A)=(0,1,2,X),(1,2,0,Y),(2,0,1,Z), A is a ready stage for i, i gets exactly its minimax share and fails toward j, and every strict endpoint in the sense of MannaSweep.endpoint for this failure has a failure k toward i.
-/

namespace MannaTriStart
open Finset MixedManna MannaSplit MannaBoundary MannaGuarantee MannaSweep MannaLink MannaTrack
set_option maxHeartbeats 4800000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3000
abbrev I := Fin 3
abbrev G := Fin 6
abbrev Alloc := G → I
def u : I → G → ℤ :=
  ![![-182,-124,-36,30,27,3],![-124,-36,-182,27,3,30],![-36,-182,-124,3,30,27]]
noncomputable def v (i : I) (t : G) : ℝ := u i t
def A : Alloc := ![2,2,0,1,2,2]
def E : Alloc := ![2,1,2,1,1,1]
def W : Alloc := ![1,2,0,0,1,1]
def D : Alloc := ![2,1,0,2,2,2]
def A1 : Alloc := ![0,1,0,0,0,2]
def E1 : Alloc := ![2,0,0,2,2,2]
def W1 : Alloc := ![0,1,2,2,2,1]
def D1 : Alloc := ![2,1,0,2,2,2]
def A2 : Alloc := ![2,1,1,1,0,1]
def E2 : Alloc := ![1,1,0,0,0,0]
def W2 : Alloc := ![2,0,1,0,2,0]
def D2 : Alloc := ![2,1,0,1,1,1]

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

theorem unpack (B : Alloc) : B = ![B 0,B 1,B 2,B 3,B 4,B 5] := by
  funext x; fin_cases x <;> rfl

theorem check (B : Alloc) : (¬ ∀ i, 0 ≤ w B i) ∧ test 0 1 2 A E W B := by
  have t : ∀ l r s x y z : I, let C : Alloc := ![l,r,s,x,y,z];
      (¬ ∀ i, 0 ≤ w C i) ∧ test 0 1 2 A E W C := by
    unfold test dom bad
    decide +kernel
  rw [unpack B]
  exact t _ _ _ _ _ _
theorem check1 (B : Alloc) : test 1 2 0 A1 E1 W1 B := by
  have t : ∀ l r s x y z : I, test 1 2 0 A1 E1 W1 ![l,r,s,x,y,z] := by
    unfold test dom bad
    decide +kernel
  rw [unpack B]
  exact t _ _ _ _ _ _
theorem check2 (B : Alloc) : test 2 0 1 A2 E2 W2 B := by
  have t : ∀ l r s x y z : I, test 2 0 1 A2 E2 W2 ![l,r,s,x,y,z] := by
    unfold test dom bad
    decide +kernel
  rw [unpack B]
  exact t _ _ _ _ _ _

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
  let σ : G → Bool := ![false,false,false,true,true,true]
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
    ready v i j k X ∧ covers v i (own v i X) ∧ fails v X i j ∧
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
  refine ⟨⟨⟨eff,e.1,⟨R,fun l => by simpa [own,cv,w] using r l⟩,
    MannaGuarantee.one ij jk ki e cov⟩,beginAt sign ij jk ki cov e,
    beginAt sign ki.symm jk.symm ij.symm cov e.swap⟩,cov,badOf _ _ _ f,?_⟩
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

end MannaTriStart

open MannaTriStart MannaTrack MannaBoundary MannaSplit MannaGuarantee MannaSweep

theorem mixed_manna_initial_stage_triangle :
    ∃ (u : Fin 3 → Fin 6 → ℝ) (X Y Z : Fin 6 → Fin 3),
      MannaCycle.same u ∧ (¬ ∃ C, ∀ i, 0 ≤ own u i C) ∧
      (ready u 0 1 2 X ∧ covers u 0 (own u 0 X) ∧ fails u X 0 1 ∧
        ∀ B, endpoint u 0 1 2 X B → fails u B 2 0) ∧
      (ready u 1 2 0 Y ∧ covers u 1 (own u 1 Y) ∧ fails u Y 1 2 ∧
        ∀ B, endpoint u 1 2 0 Y B → fails u B 0 1) ∧
      (ready u 2 0 1 Z ∧ covers u 2 (own u 2 Z) ∧ fails u Z 2 0 ∧
        ∀ B, endpoint u 2 0 1 Z B → fails u B 1 2) := by
  refine ⟨v,A,A1,A2,sign,nonneg,?_,?_,?_⟩
  · apply record 0 1 2 (by decide) (by decide) (by decide) A E W D (fun B => (check B).2)
    all_goals try unfold bad
    all_goals decide +kernel
  · apply record 1 2 0 (by decide) (by decide) (by decide) A1 E1 W1 D1 check1
    all_goals try unfold bad
    all_goals decide +kernel
  · apply record 2 0 1 (by decide) (by decide) (by decide) A2 E2 W2 D2 check2
    all_goals try unfold bad
    all_goals decide +kernel
