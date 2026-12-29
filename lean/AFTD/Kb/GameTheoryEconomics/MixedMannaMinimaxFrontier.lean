import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaLastPairedBarrier
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepTop
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# mixed_manna_minimax_frontier

Topic: fair_division   Node: c5d913bf3631

Provenance: helper lemma. IN-3298. Step toward ef1_po_mixed_manna_three_agents, OP-13, arXiv:1807.10684. Uses the opposite-failure crossing from mixed_manna_opposite_violations.

Fix three distinct roles i,j,k and signed real additive rows of common weak sign per item. Let t be a floor such that every three-bundle partition has a bundle worth at least t in row i. An edge assignment is Pareto efficient, gives i at least t, and is Pareto efficient for j and k alone among assignments meeting the floor. It gives j strictly more than any assignment with i meeting the floor and an ordered EF1 failure j toward k, and symmetrically for k. An edge assignment exists. At every edge assignment every ordered EF1 failure has source i.
-/

namespace MannaGuarantee
open MannaBoundary MannaCycle MannaSplit MixedManna Finset
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {t : ℝ} {B : Assignment m}

def clears (v : Profile m) (i j k : Fin 3) (t : ℝ) (B : Assignment m) :=
  ∀ A, t ≤ own v i A → fails v A j k → own v j A < own v j B

def live (v : Profile m) (i j k : Fin 3) (t : ℝ) (B : Assignment m) :=
  t ≤ own v i B ∧ clears v i j k t B ∧ clears v i k j t B

def edge (v : Profile m) (i j k : Fin 3) (t : ℝ) (B : Assignment m) :=
  live v i j k t B ∧ efficient v B ∧
  (∀ D, t ≤ own v i D → own v j B ≤ own v j D → own v k B ≤ own v k D →
    own v j D ≤ own v j B ∧ own v k D ≤ own v k B)

def covers (v : Profile m) (i : Fin 3) (t : ℝ) :=
  ∀ D : Assignment m, ∃ l, t ≤ value v D i l

theorem single (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (ex : ∃ D, t ≤ own v i D) :
    ∃ B, t ≤ own v i B ∧ clears v i j k t B := by
  obtain ⟨B,h,hi⟩ := chooseMax (fun D => t ≤ own v i D) (own v j) ex
  refine ⟨B,h,?_⟩
  intro A a f
  obtain ⟨D,d,w⟩ := raise_own v A j k i ij.symm ki f
  exact d.trans_le (hi D (a.trans_eq w))

theorem simultaneous (hs : same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (ex : ∃ D, t ≤ own v i D) :
    ∃ B, live v i j k t B := by
  by_cases h : ∃ D, t ≤ own v i D ∧ fails v D j k
  · by_cases g : ∃ D, t ≤ own v i D ∧ fails v D k j
    · obtain ⟨A,⟨a,f⟩,s⟩ := chooseMax (fun D => t ≤ own v i D ∧ fails v D j k) (own v j) h
      obtain ⟨B,⟨b,r⟩,z⟩ := chooseMax (fun D => t ≤ own v i D ∧ fails v D k j) (own v k) g
      obtain ⟨C,x,y,w⟩ := crossing v hs j k i jk ki ij A B f r
      exact ⟨C,(le_min a b).trans w,fun D l d => (s D ⟨l,d⟩).trans_lt x,
        fun D l d => (z D ⟨l,d⟩).trans_lt y⟩
    obtain ⟨B,b,d⟩ := single ij jk ki ex
    exact ⟨B,b,d,fun C l c => (g ⟨C,l,c⟩).elim⟩
  obtain ⟨B,b,d⟩ := single ki.symm jk.symm ij.symm ex
  exact ⟨B,b,fun C l c => (h ⟨C,l,c⟩).elim,d⟩

theorem live.up (b : live v i j k t B) (D : Assignment m)
    (d : t ≤ own v i D) (x : own v j B ≤ own v j D) (y : own v k B ≤ own v k D) :
    live v i j k t D :=
  ⟨d,fun A a f => (b.2.1 A a f).trans_le x,fun A a f => (b.2.2 A a f).trans_le y⟩

theorem frontier (hs : same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (ex : ∃ D, t ≤ own v i D) : ∃ B, edge v i j k t B := by
  obtain ⟨A,a,h⟩ := chooseMax (live v i j k t) (fun D => own v j D + own v k D)
    (simultaneous hs ij jk ki ex)
  obtain ⟨B,p,w⟩ := improve v A
  have b := a.up B (a.1.trans (w i)) (w j) (w k)
  refine ⟨B,b,p,?_⟩
  intro D d x y
  have l := (h D (b.up D d x y)).trans (add_le_add (w j) (w k))
  constructor <;> linarith only [l,x,y]

theorem edge.swap (b : edge v i j k t B) : edge v i k j t B :=
  ⟨⟨b.1.1,b.1.2.2,b.1.2.1⟩,b.2.1,fun D d x y => (b.2.2 D d y x).symm⟩

theorem total (v : Profile m) (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (D : Assignment m) :
    value v D i i + value v D i j + value v D i k = ∑ x, v i x := by
  have e : ({i,j,k} : Finset (Fin 3)) = univ := by
    ext x
    simp only [mem_insert,mem_singleton,mem_univ,iff_true]
    exact MannaGuards.cover i j k x ij jk ki
  have h := MannaCrest.total v D i
  rw [← Fin.sum_univ_three (value v D i),← e,sum_insert (by simp [ij,ki.symm]),
    sum_insert (by simp [jk]),sum_singleton] at h
  exact (add_assoc _ _ _).trans h
end MannaGuarantee

namespace MannaGuarantee
open MannaBoundary MannaCycle MannaSplit MixedManna Finset
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {t : ℝ} {B : Assignment m}
set_option maxHeartbeats 1800000

theorem safe (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (b : edge v i j k t B) (h : covers v i t) : ¬ fails v B j i := by
  intro f
  obtain ⟨W,up,both,w,eq⟩ := MannaThird.parts v j i k ij.symm ki.symm jk.symm B f
  obtain ⟨l,d⟩ := h W
  rcases MannaGuards.cover i j k l ij jk ki with he|he|he <;> subst l
  · exact up.not_ge (b.2.2 W d up.le w.ge).1
  · let D := Equiv.swap i j ∘ W
    have di : allocation_bundle D i = allocation_bundle W j := by
      simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap i j) W j
    have dj : allocation_bundle D j = allocation_bundle W i := by
      simpa only [Equiv.swap_apply_left] using bundle_relabel (Equiv.swap i j) W i
    have dk : allocation_bundle D k = allocation_bundle W k := by
      simpa only [Equiv.swap_apply_of_ne_of_ne ki jk.symm] using bundle_relabel (Equiv.swap i j) W k
    have hi : t ≤ own v i D := by simpa only [own,value,di] using d
    have hj : own v j B < own v j D := by simpa only [own,value,dj] using both
    have hk : own v k B ≤ own v k D := by simpa only [own,value,dk] using w.ge
    exact hj.not_ge (b.2.2 D hi hj.le hk).1
  obtain ⟨D,g,dj,di⟩ := MannaCrest.flip v B j i k ij.symm ki.symm jk.symm f
  have hi : t ≤ own v i D := by
    rw [di]
    linarith only [total v i j k ij jk ki B,total v i j k ij jk ki W,d,eq]
  exact (b.1.2.1 D hi g).not_ge dj.ge

theorem possible (v : Profile m) (i : Fin 3) (t : ℝ) (h : covers v i t) :
    ∃ A, t ≤ own v i A := by
  obtain ⟨l,d⟩ := h (fun _ => 0)
  let A : Assignment m := fun _ => 0
  have e : allocation_bundle (Equiv.swap i l ∘ A) i = allocation_bundle A l := by
    simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap i l) A l
  exact ⟨Equiv.swap i l ∘ A,by simpa only [own,value,e] using (show t ≤ value v A i l from d)⟩

theorem one (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (b : edge v i j k t B) (h : covers v i t) :
    ∀ x y, fails v B x y → x = i := by
  have n1 : ¬ fails v B j k := fun f => (lt_irrefl _) (b.1.2.1 B b.1.1 f)
  have n2 : ¬ fails v B k j := fun f => (lt_irrefl _) (b.1.2.2 B b.1.1 f)
  have n3 := safe ij jk ki b h
  have n4 := safe ki.symm jk.symm ij.symm b.swap h
  intro x y f
  have xy : x ≠ y := by rintro rfl; exact lt_irrefl _ f.1
  rcases MannaGuards.cover i j k x ij jk ki with he|he|he <;> subst x
  · rfl
  · rcases MannaGuards.cover i j k y ij jk ki with he|he|he <;> subst y
    · exact (n3 f).elim
    · exact (xy rfl).elim
    exact (n1 f).elim
  rcases MannaGuards.cover i j k y ij jk ki with he|he|he <;> subst y
  · exact (n4 f).elim
  · exact (n2 f).elim
  exact (xy rfl).elim

end MannaGuarantee

open MannaGuarantee MannaBoundary MannaSplit MixedManna

theorem mixed_manna_minimax_frontier (m : ℕ) (v : Fin 3 → Fin m → ℝ) (hs : MannaCycle.same v)
    (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (t : ℝ)
    (h : MannaGuarantee.covers v i t) :
    (∃ A, MannaGuarantee.edge v i j k t A) ∧
      ∀ B, MannaGuarantee.edge v i j k t B → ∀ x y, MannaSplit.fails v B x y → x = i := by
  exact ⟨frontier hs ij jk ki (possible v i t h),fun _ b => one ij jk ki b h⟩
