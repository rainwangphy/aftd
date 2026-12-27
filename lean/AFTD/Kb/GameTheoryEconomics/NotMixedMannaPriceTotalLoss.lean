import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary

/-!
# not_mixed_manna_price_total_loss

Topic: fair_division   Node: 5173254f6893

Provenance: original. Related work: OP-13, arXiv:1807.10684. Counterexample to mixed_manna_price_total_loss. Experiments 84107, 84109 and 84110.

The universal assertion mixed_manna_price_total_loss is false. For some three-agent instance satisfying the specified corner hypotheses there is no complete EF1 Pareto-efficient assignment that strictly improves the utility of agent 0 from 00 and keeps the sum of the positive losses of the other two agents below the smaller of the two moving magnitudes for agent 2.
-/

namespace MannaLargeSwitch
open Finset MixedManna MannaSplit MannaCycle
abbrev I := Fin 3
abbrev G := Fin 8
abbrev Alloc := G → I
def u : I → G → ℤ :=
  ![![600,-100,2,2,360,180,-299,-299],![500,-30,8,8,400,194,-299,-299],
    ![600,-30,6,6,400,194,-299,-299]]
def a : MannaWindow.Corners 8 := fun r s =>
  ![if r then 0 else 2,if s then 1 else 2,1,1,2,2,2,2]
def z (A : Alloc) (i : I) : ℤ := ∑ x ∈ allocation_bundle A i, u i x
def bad (A : Alloc) (i j : I) : Prop :=
  z A i < ∑ x ∈ allocation_bundle A j, u i x ∧
    ∀ x ∈ allocation_bundle A i ∪ allocation_bundle A j,
      (∑ y ∈ (allocation_bundle A i).erase x, u i y) <
       ∑ y ∈ (allocation_bundle A j).erase x, u i y
noncomputable def v (i : I) (x : G) : ℝ := u i x
theorem castZ (A : Alloc) (i : I) : value v A i i = (z A i : ℝ) := by
  simp only [v,value,z,Int.cast_sum]
theorem vf (X : Alloc) (i j : I) : bad X i j ↔ fails v X i j := by
  simp only [bad,z,fails,value,v,← Int.cast_sum,Int.cast_lt]

def better (X Y : Alloc) := (∀ i, z X i ≤ z Y i) ∧ ∃ i, z X i < z Y i


def fast (A : Alloc) (i : I) :=
  (if A 0 = i then u i 0 else 0) +
  (if A 1 = i then u i 1 else 0) +
  (if A 2 = i then u i 2 else 0) +
  (if A 3 = i then u i 3 else 0) +
  (if A 4 = i then u i 4 else 0) +
  (if A 5 = i then u i 5 else 0) +
  (if A 6 = i then u i 6 else 0) +
  (if A 7 = i then u i 7 else 0)

theorem quick (A : Alloc) (i : I) : fast A i = z A i := by
  simp [z,allocation_bundle,Finset.sum_filter,Fin.sum_univ_succ,fast,add_assoc]

def block (X : Alloc) : Prop :=
  536 < fast X 2 → 0 < fast X 0 → -14 < fast X 1 →
    bad X 0 1 ∨ bad X 0 2 ∨
    better X ![0,2,1,2,2,2,0,0] ∨ better X ![0,2,2,2,2,2,0,0] ∨
    better X ![0,2,0,2,2,2,0,0]

set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 2700
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000

theorem check0 : ∀ j k l m n p q : I, block ![0,j,k,l,m,n,p,q] := by
  unfold block better bad
  decide +kernel

theorem check1 : ∀ j k l m n p q : I, block ![1,j,k,l,m,n,p,q] := by
  unfold block better bad
  decide +kernel

theorem check2 : ∀ j k l m n p q : I, block ![2,j,k,l,m,n,p,q] := by
  unfold block better bad
  decide +kernel

theorem allCheck (X : Alloc) : block X := by
  have eq : ![X 0,X 1,X 2,X 3,X 4,X 5,X 6,X 7] = X := by funext i; fin_cases i <;> rfl
  rw [← eq]
  generalize X 0 = i
  fin_cases i
  · exact check0 _ _ _ _ _ _ _
  · exact check1 _ _ _ _ _ _ _
  · exact check2 _ _ _ _ _ _ _
theorem noDom (X Y : Alloc) (hp : efficient v X) : ¬ better X Y := by
  intro dom
  apply hp
  refine ⟨Y,?_⟩
  simpa only [better,castZ,Int.cast_le,Int.cast_lt] using dom

theorem signs : same v := by
  refine ⟨fun x => decide (x ≠ 1 ∧ x < 6),?_⟩
  have sign : ∀ i x, if decide (x ≠ 1 ∧ x < 6) then 0 ≤ u i x else u i x ≤ 0 := by
    decide +kernel
  intro i x
  have t := sign i x
  unfold v
  split <;> rename_i h <;> simp only [h,if_true] at t <;> exact_mod_cast t

theorem square : MannaWindow.cell v 0 1 a := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  simp only [v,Int.cast_le]
  decide +kernel

theorem arrows : MannaWindow.pattern v a := by
  refine ⟨?_, Or.inr ?_, Or.inl ?_, Or.inl ?_⟩ <;>
    simp only [← vf] <;> unfold bad <;> decide +kernel


theorem prices : v 2 0 = 600 ∧ v 2 1 = -30 := by
  simp only [v]
  norm_cast

theorem levels : value v (a false false) 0 0 = 0 ∧ value v (a false false) 1 1 = 16 ∧
    value v (a false false) 2 2 = 566 := by
  simp only [castZ]
  norm_cast

theorem stop (X : Alloc) (hf : fair v X) (hp : efficient v X)
    (h0 : 0 < value v X 0 0) (h1 : -14 < value v X 1 1) (h2 : 536 < value v X 2 2) :
    False := by
  have good (i j : I) : ¬ bad X i j := by
    intro f
    have q := (vf X i j).mp f
    rcases hf i j with t|⟨x,hx,t⟩
    · exact (not_lt_of_ge t) q.1
    exact (not_lt_of_ge t) (q.2 x hx)
  have nd (Y) := noDom X Y hp
  rw [castZ] at h0 h1 h2
  have f := allCheck X
  simp only [block,quick,good,nd,or_false] at f
  exact f (by exact_mod_cast h2) (by exact_mod_cast h0) (by exact_mod_cast h1)

end MannaLargeSwitch
open MannaLargeSwitch MixedManna MannaWindow

theorem not_mixed_manna_price_total_loss :
    ¬ (∀ (m : ℕ) (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : MannaWindow.Corners m),
      MannaCycle.same v → MannaWindow.cell v g c A → 0 < v 2 g → v 2 c < 0 →
      MannaWindow.pattern v A → ∃ B, MixedManna.fair v B ∧ MixedManna.efficient v B ∧
        MixedManna.value v (A false false) 0 0 < MixedManna.value v B 0 0 ∧
        max 0 (MixedManna.value v (A false false) 1 1 - MixedManna.value v B 1 1) +
        max 0 (MixedManna.value v (A false false) 2 2 - MixedManna.value v B 2 2) <
          min (v 2 g) (-v 2 c)) := by
  intro step
  obtain ⟨pg,qc⟩ := prices
  obtain ⟨X,hf,hp,h0,h⟩ := step 8 v 0 1 a signs square (by rw [pg]; norm_num)
    (by rw [qc]; norm_num) arrows
  obtain ⟨x,y,z⟩ := levels
  rw [x] at h0
  rw [y,z,pg,qc] at h
  apply stop X hf hp h0 <;> grind
