import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaQualifiedEndpoint
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.Enum

/-!
# mixed_manna_strict_endpoint_obstruction

Topic: fair_division   Node: 0c33fb4216b4

Provenance: original. Related work: OP-13, arXiv:1807.10684. IN-3241, experiments 87210, 87211, 87215, 87306, 87307, 87330. A cyclic perturbation making all subset sums distinct refutes the generic variant of mixed_manna_endpoint_escape.

For three additive real rows on six items of weakly common signs, consider all complete assignments. A failure i toward j of EF1 is qualified if every failure k toward j strictly improving i over it gives k strictly less than its original utility, with k the other agent. There are such rows with no zero singleton value and with all 64 subset sums pairwise distinct in every row, satisfying the following. Every agent is the target of some qualified failure. For each qualified failure i toward j at A maximizing i's own utility among all its qualified failures, form a region by requiring i to improve strictly and k to strictly beat its own utility at every failure k toward j that strictly improves i over A. Every Pareto-efficient assignment maximizing j over this region and then k on ties has an EF1 failure from k toward i.
-/

namespace MannaCirc
open Finset MannaCycle MannaSplit MixedManna
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3000
abbrev I := Fin 3
abbrev G := Fin 6
abbrev Alloc := G → I

open MannaBoundary MannaSweep
def u : I → G → ℤ :=
  ![![-24,-109,-70,34,7,20],![-70,-24,-109,20,34,7],![-109,-70,-24,7,20,34]]
noncomputable def v (i : I) (t : G) : ℝ := u i t
def a : I → Alloc := ![![0,1,1,2,1,0],![2,1,2,1,0,2],![0,0,2,0,2,1]]
def t : I → Alloc := ![![1,1,2,2,2,2],![0,2,2,0,0,0],![0,1,0,1,1,1]]
def r : I → Alloc := ![![0,2,1,0,2,1],![2,1,0,2,1,0],![1,0,2,1,0,2]]
def x : I → Alloc := ![![0,1,1,0,0,0],![2,0,2,1,0,0],![0,0,1,1,2,1]]
def y : I → Alloc := ![![0,2,1,0,0,1],![0,1,0,0,1,2],![1,0,2,0,0,2]]
def z (B : Alloc) (i j : I) := ∑ t ∈ allocation_bundle B j, u i t
def w (B : Alloc) (i : I) := z B i i
def bad (B : Alloc) (i j : I) : Prop :=
  w B i < z B i j ∧ ∀ t ∈ allocation_bundle B i ∪ allocation_bundle B j,
    (∑ y ∈ (allocation_bundle B i).erase t, u i y) <
      ∑ y ∈ (allocation_bundle B j).erase t, u i y
theorem cz (B : Alloc) (i j : I) : value v B i j = (z B i j : ℝ) := by
  simp [value,v,z]
theorem cw (B : Alloc) (i : I) : value v B i i = (w B i : ℝ) := cz _ _ _
theorem vf (B : Alloc) (i j : I) : fails v B i j ↔ bad B i j := by
  simp only [fails,bad,w,z,value,v,← Int.cast_sum,Int.cast_lt]

def tab (i : I) (B : Alloc) : Prop :=
  (-4 < w B i →
    (bad B (i+1) (i+2) → w B (i+1) ≤ -102) ∧
    (bad B i (i+2) → w B i < 10 ∧ w B (i+1) ≤ -133) ∧
    (-102 < w B (i+1) → 37 ≤ w B (i+2) → bad B (i+1) i)) ∧
  (-4 ≤ w B i → bad B i (i+1) → w B i < 10 ∧ w B (i+2) ≤ -71)

theorem finite (i : I) (B : Alloc) : tab i B := by
  have enum : ∀ j l n o p q i : I, tab i ![j,l,n,o,p,q] := by
    unfold tab bad
    decide +kernel
  have e : B = ![B 0,B 1,B 2,B 3,B 4,B 5] := by funext j; fin_cases j <;> rfl
  rw [e]
  exact enum _ _ _ _ _ _ _

theorem selected (i : I) : qual v i (i+2) (i+1) (a i) ∧ own v i (a i) = -4 := by
  have h : ∀ i, bad (a i) i (i+2) ∧ w (a i) i = -4 ∧ w (a i) (i+1) = -99 := by
    unfold bad
    decide +kernel
  simp only [qual,own,cw,vf]
  norm_cast
  obtain ⟨f,g,b⟩ := h i
  refine ⟨⟨f,fun D d l => ?_⟩,g⟩
  rw [g] at l
  rw [b]
  exact lt_of_le_of_lt (((finite i D).1 l).1 d) (by decide)

theorem witnesses (i : I) :
    (fails v (x i) (i+1) (i+2) ∧ 10 ≤ own v i (x i) ∧ own v (i+1) (x i) = -133) ∧
    (fails v (y i) (i+2) (i+1) ∧ 10 ≤ own v i (y i) ∧ -71 ≤ own v (i+2) (y i)) ∧
    (fails v (r i) (i+1) (i+2) ∧ -4 < own v i (r i) ∧ own v (i+1) (r i) = -102) ∧
    (-4 < own v i (t i) ∧ -102 < own v (i+1) (t i) ∧ own v (i+2) (t i) = 37) := by
  simp only [own,cw,vf]
  norm_cast
  revert i
  unfold bad
  decide +kernel

theorem dataR (i : I) (B : Alloc) :
  (-4 < own v i B →
    (fails v B (i+1) (i+2) → own v (i+1) B ≤ -102) ∧
    (fails v B i (i+2) → own v i B < 10 ∧ own v (i+1) B ≤ -133) ∧
    (-102 < own v (i+1) B → 37 ≤ own v (i+2) B → fails v B (i+1) i)) ∧
  (-4 ≤ own v i B → fails v B i (i+1) → own v i B < 10 ∧ own v (i+2) B ≤ -71) := by
  simp only [own,cw,vf]
  norm_cast
  exact finite i B

theorem block (i : I) (A : Alloc) (q : qual v i (i+2) (i+1) A) : own v i A ≤ -4 := by
  by_contra! h
  obtain ⟨g,hi,ho⟩ := (witnesses i).1
  obtain ⟨lo,sm⟩ := ((dataR i A).1 h).2.1 q.1
  exact (q.2 (x i) g (lo.trans_le hi)).not_ge (sm.trans_eq ho.symm)

theorem flip (i : I) (A : Alloc) (q : qual v i (i+1) (i+2) A) : own v i A < -4 := by
  by_contra! h
  obtain ⟨g,hi,ho⟩ := (witnesses i).2.1
  obtain ⟨lo,sm⟩ := (dataR i A).2 h q.1
  exact (q.2 (y i) g (lo.trans_le hi)).not_ge (sm.trans ho)

theorem closed (i : I) (A B : Alloc) (p : peak v i (i+2) (i+1) A)
    (e : endpoint v i (i+2) (i+1) A B) : fails v B (i+1) i := by
  have h : own v i A = -4 := le_antisymm (block i A p.1)
    ((selected i).2.symm.trans_le (p.2 (a i) (Or.inl (selected i).1)))
  obtain ⟨⟨f,ri,rk⟩,ti,tk,tj⟩ := (witnesses i).2.2
  have good : region v i (i+2) (i+1) A (t i) :=
    ⟨h.trans_lt ti,fun D d hi => (((dataR i D).1 (h.symm.trans_lt hi)).1 d).trans_lt tk⟩
  have cj := (e.2.2 (t i) good).1
  exact ((dataR i B).1 (h.symm.trans_lt e.1.1)).2.2
    (rk.symm.trans_lt (e.1.2 (r i) f (h.trans_lt ri))) (tj.symm.trans_le cj)

theorem no : ¬ MannaSweep.escape v := by
  intro ef
  have all (j : I) : ∃ i k A, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ qual v i j k A := by
    obtain ⟨i,hi⟩ := (show ∀ j : I, ∃ i : I, j = i+2 by decide) j
    subst j
    have c := (show ∀ i : I, i ≠ i+2 ∧ i+2 ≠ i+1 ∧ i+1 ≠ i by decide) i
    exact ⟨i,i+1,a i,c.1,c.2.1,c.2.2,(selected i).1⟩
  obtain ⟨i,j,k,A,B,ij,jk,ki,p,e,n⟩ := ef all
  have cases3 : ∀ i j k : I, i ≠ j → j ≠ k → k ≠ i →
      (j=i+2 ∧ k=i+1) ∨ (j=i+1 ∧ k=i+2) := by decide
  rcases cases3 i j k ij jk ki with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact n (closed i A B p e)
  exact (flip i A p.1).not_ge ((selected i).2.symm.trans_le (p.2 (a i) (Or.inr (selected i).1)))

end MannaCirc

theorem mixed_manna_strict_endpoint_obstruction :
    ∃ v : Fin 3 → Fin 6 → ℝ, MannaCycle.same v ∧
      (∀ i x, v i x ≠ 0) ∧
      (∀ i, Function.Injective (fun S : Finset (Fin 6) => ∑ x ∈ S, v i x)) ∧
      ¬ MannaSweep.escape v := by
  refine ⟨MannaCirc.v,?_,?_,?_,MannaCirc.no⟩
  · refine ⟨fun x => decide (3 ≤ x.val),?_⟩
    have g : ∀ (i : Fin 3) (x : Fin 6), if decide (3 ≤ x.val) then 0 ≤ MannaCirc.u i x else MannaCirc.u i x ≤ 0 := by
      decide +kernel
    intro i x
    split <;> rename_i hx <;> specialize g i x <;> simp [MannaCirc.v,hx] at g ⊢ <;> exact g
  · have nz : ∀ i x, MannaCirc.u i x ≠ 0 := by decide +kernel
    simpa only [MannaCirc.v, ne_eq, Int.cast_eq_zero] using nz
  · have inj : ∀ (i : Fin 3) (S T : Finset (Fin 6)),
        (∑ x ∈ S, MannaCirc.u i x) = (∑ x ∈ T, MannaCirc.u i x) → S = T := by
      decide +kernel
    intro i S T h
    apply inj i
    simpa only [MannaCirc.v, ← Int.cast_sum, Int.cast_inj] using h
