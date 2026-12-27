import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaEf1PairAtEveryFloor
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# not_mixed_manna_cyclic_escape

Topic: fair_division   Node: 76bcf20bd272

Provenance: original. Related work: OP-13, arXiv:1807.10684. Refutes the intermediate hypothesis of ef1_po_mixed_manna_three_of_cyclic_escape at a joint boundary, not the existence conjecture. Experiments 81183 and 81251 motivated the thresholds. Experiment 82690 found the ten-item counterexample.

There is an instance for some m with the following properties. There are three agents with additive real utilities on m items. All assignments are complete. A failure from i toward j means i envies j even after any one deletion from the two bundles. Suppose signs are weakly common on each item, meaning all three values are nonnegative or all three nonpositive. Let q be three real utility thresholds. No allocation strictly beats all three, and in every failure at least one of the source and the outside agent is at or below its threshold. Take distinct i,j,k. For each direction from i toward j, j toward k, and k toward i, some allocation witnesses a failure with both the failing source and the outside agent at least at threshold. It has no escape. An escape consists of an agent t and a complete allocation B meeting t’s threshold and strictly exceeding the other two thresholds. For every failure from t at or above its own threshold, the agent outside that comparison must have strictly smaller own utility than in B. For every failure from l toward r within the other pair with t at or above its threshold, l must have strictly smaller own utility than in B.
-/

namespace MannaBlock
open Finset MixedManna MannaSplit MannaBoundary MannaCycle
abbrev I := Fin 3
abbrev G := Fin 10
abbrev Alloc := G → I
def u : I → G → ℤ :=
  ![![9,10,10,0,0,0,3,4,4,-30],![3,4,4,9,10,10,0,0,0,-30],![0,0,0,3,4,4,9,10,10,-30]]
def a : Alloc := ![0,1,1,2,2,2,2,2,2,2]
def b : Alloc := ![0,0,0,1,2,2,0,0,0,0]
def c : Alloc := ![1,1,1,1,1,1,2,0,0,1]
def z (A : Alloc) (i j : I) : ℤ := ∑ x ∈ allocation_bundle A j, u i x
def bad (A : Alloc) (i j : I) : Prop :=
  z A i i < z A i j ∧
    ∀ x ∈ allocation_bundle A i ∪ allocation_bundle A j,
      (∑ y ∈ (allocation_bundle A i).erase x, u i y) <
       ∑ y ∈ (allocation_bundle A j).erase x, u i y
noncomputable def v (i : I) (x : G) : ℝ := u i x
noncomputable def q : Levels := fun _ => 9
theorem castZ (A : Alloc) (i j : I) : value v A i j = (z A i j : ℝ) := by
  simp only [v,value,z,Int.cast_sum]
theorem vf (X : Alloc) (i j : I) : bad X i j ↔ fails v X i j := by
  simp only [bad,z,fails,value,v,← Int.cast_sum,Int.cast_lt]

theorem tot (i : I) : (∑ x, u i x) = 10 := by revert i; decide +kernel
theorem pos (i : I) (x : G) (h : x ≠ 9) : 0 ≤ u i x := by
  revert h x i
  decide +kernel

theorem sumall (A : Alloc) (i : I) : ∑ j, z A i j = 10 := by
  simpa only [z,allocation_bundle,sum_filter] using
    (show (∑ j : I, ∑ x : G, if A x = j then u i x else 0) = 10 by
      rw [sum_comm]; simpa using tot i)

theorem forced (A : Alloc) (k : I) (hk : A 9 = k) (h : 8 ≤ z A k k) :
    ∀ x : G, 3 ≤ u k x → A x = k := by
  have eq : z A k k + (∑ x ∈ (allocation_bundle A k)ᶜ, u k x) = 10 :=
    (sum_add_sum_compl (allocation_bundle A k) (u k)).trans (tot k)
  have nine : (9 : G) ∈ allocation_bundle A k := by simp [allocation_bundle,hk]
  intro x hx
  by_contra ne
  have mem : x ∈ (allocation_bundle A k)ᶜ := by simp [allocation_bundle,ne]
  have g : u k x ≤ ∑ t ∈ (allocation_bundle A k)ᶜ, u k t :=
    single_le_sum (f := u k) (fun t ht => pos k t (by
      rintro rfl
      exact mem_compl.mp ht nine)) mem
  omega

def check (A : Alloc) : Prop :=
  (∀ i j, 9 < z A i i → ¬ bad A i j) ∧
  ((∀ i, 8 ≤ z A i i) → (∃ i, z A i i = 8) ∧ (∑ i, z A i i) = 27)

set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
theorem small : ∀ x y w : I,
    check ![0,0,0,x,y,w,0,0,0,0] ∧
    check ![1,1,1,1,1,1,x,y,w,1] ∧
    check ![x,y,w,2,2,2,2,2,2,2] := by
  unfold check bad
  decide +kernel

theorem checks (A : Alloc) (h : 8 ≤ z A (A 9) (A 9)) : check A := by
  generalize hk : A 9 = k at h
  have g := forced A k hk h
  have e : ![A 0,A 1,A 2,A 3,A 4,A 5,A 6,A 7,A 8,A 9] = A := by
    funext i; fin_cases i <;> rfl
  fin_cases k
  · have r := (small (A 3) (A 4) (A 5)).1
    rw [g 0 (by decide),g 1 (by decide),g 2 (by decide),g 6 (by decide),g 7 (by decide),
      g 8 (by decide),hk] at e
    exact e ▸ r
  · have r := (small (A 6) (A 7) (A 8)).2.1
    rw [g 0 (by decide),g 1 (by decide),g 2 (by decide),g 3 (by decide),g 4 (by decide),
      g 5 (by decide),hk] at e
    exact e ▸ r
  · have r := (small (A 0) (A 1) (A 2)).2.2
    rw [g 3 (by decide),g 4 (by decide),g 5 (by decide),g 6 (by decide),g 7 (by decide),
      g 8 (by decide),hk] at e
    exact e ▸ r

theorem noBox : ¬∃ A : Alloc, ∀ i, q i ≤ own v i A := by
  rintro ⟨A,h⟩
  have hh (i : I) : 9 ≤ z A i i := by
    have hi := h i
    rw [own,castZ,q] at hi
    exact_mod_cast hi
  have low (i : I) : 8 ≤ z A i i := by have := hh i; omega
  obtain ⟨i,hi⟩ := ((checks A (low _)).2 low).1
  have := hh i
  omega

theorem still : quiet v q := by
  intro A s t f p
  have ne : s ≠ t := by rintro rfl; exact lt_irrefl _ f.1
  have hi := p s ne
  rw [own,castZ,q] at hi
  have hs : 9 < z A s s := by exact_mod_cast hi
  by_cases h : A 9 = t
  · have hsum : z A s s + z A s t ≤ ∑ j, z A s j := by
      rw [← Finset.sum_pair ne]
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro j _ hj
      apply sum_nonneg
      intro x hx
      apply pos
      rintro rfl
      have je : t = j := h.symm.trans (mem_filter.mp hx).2
      exact hj (by simp [je])
    rw [sumall] at hsum
    have : z A s s < z A s t := ((vf A s t).mpr f).1
    omega
  have g := p (A 9) h
  rw [own,castZ,q] at g
  have h9 : 9 < z A (A 9) (A 9) := by exact_mod_cast g
  exact (checks A (by omega)).1 s t hs ((vf A s t).mpr f)

theorem po (A : Alloc) (h : ∀ i, 8 ≤ z A i i) (he : ∑ i, z A i i = 27) :
    efficient v A := by
  rintro ⟨B,ge,i,gt⟩
  simp only [castZ,Int.cast_le,Int.cast_lt] at ge gt
  have hB (j) := (h j).trans (ge j)
  have hb := ((checks B (hB _)).2 hB).2
  have lt := sum_lt_sum (s := univ) (f := fun j => z A j j) (g := fun j => z B j j)
    (fun j _ => ge j) ⟨i,mem_univ _,gt⟩
  omega

theorem cycle : active v q 0 1 2 a ∧ active v q 1 2 0 b ∧ active v q 2 0 1 c := by
  simp only [active,← vf,own,castZ,q]
  norm_cast

theorem signs : same v := by
  refine ⟨fun x => decide (x ≠ 9),?_⟩
  intro i x
  by_cases h : x = 9
  · subst x
    have neg : ∀ i, u i 9 ≤ 0 := by decide +kernel
    simpa [v] using (show (u i 9 : ℝ) ≤ 0 by exact_mod_cast neg i)
  simpa [v,h] using (show (0:ℝ) ≤ (u i x : ℝ) by exact_mod_cast pos i x h)

theorem all_po : efficient v a ∧ efficient v b ∧ efficient v c := by
  exact ⟨po a (by decide +kernel) (by decide +kernel), po b (by decide +kernel) (by decide +kernel),
    po c (by decide +kernel) (by decide +kernel)⟩

end MannaBlock
open MannaBlock MannaCycle MannaBoundary

theorem not_mixed_manna_cyclic_escape :
    ¬ (∀ (m : ℕ) (v : Fin 3 → Fin m → ℝ), MannaCycle.same v → MannaCycle.cycleStep v) := by
  intro step
  have cl : closedAt v q := by
    rintro ⟨D,d⟩
    exact noBox ⟨D,fun i => (d i).le⟩
  obtain ⟨k,B,hk,hi,_⟩ := step 10 v signs q 0 1 2 (by decide) (by decide) (by decide)
    cl still ⟨a,cycle.1⟩ ⟨b,cycle.2.1⟩ ⟨c,cycle.2.2⟩
  exact noBox ⟨B,fun i => by
    by_cases e : i = k
    · exact e.symm ▸ hk
    exact (hi i e).le⟩
