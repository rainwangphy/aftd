import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_minimax_cutoff_obstruction

Topic: fair_division   Node: a242bb5dc05c

Provenance: original. Related work: OP-13, arXiv:1807.10684. IN-3298. Counterexample to strengthening mixed_manna_minimax_frontier by requiring a fair representative under the same two thresholds. Integer verification adapted from mixed_manna_first_step_extension_obstruction. IN-3314 resumes this construction.

There exist a real signed additive valuation matrix v of type Fin 3 → Fin 7 → ℝ and a complete assignment F of type Fin 7 → Fin 3. Both v and F are existentially quantified. F is Pareto efficient (MixedManna.efficient), EF1 (MixedManna.fair) and gives each agent at least −5. For every agent i there are j,k so i,j,k are distinct, with the following properties. In every partition some part is worth at least −9 in row i, and some partition has every part worth at most −9 in row i. There is an assignment X giving i exactly −9 and j exactly −5 with an EF1 failure j toward k, and an assignment Y giving i exactly −9 and k exactly −5 with a failure k toward j (MannaSplit.fails). Every Pareto efficient EF1 assignment giving i at least −9 leaves j or k at most −5. Here the value of part l in row i for assignment B is MixedManna.value v B i l. EF1 permits at most one deletion total from either bundle per comparison. The integer-valued instance in the proof supplies a witness for the existentially quantified matrix.
-/

namespace MannaMiniBlock
open Finset MixedManna MannaSplit
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3000

abbrev I := Fin 3
abbrev G := Fin 7
abbrev Alloc := G → I
def u : I → G → ℤ := ![![-4,-6,-3,-2,-3,-13,3],![-3,-4,-6,-13,-2,-3,3],![-6,-3,-4,-3,-13,-2,3]]
noncomputable def v (i : I) (t : G) : ℝ := u i t
def j : I → I := ![1,2,0]
def k : I → I := ![2,0,1]
def P : I → Alloc := ![![1,0,0,1,1,2,2],![0,1,0,2,1,1,2],![0,0,1,1,2,1,2]]
def X : I → Alloc := ![![0,2,0,0,1,1,2],![1,1,0,2,1,2,0],![1,2,2,0,0,2,1]]
def Y : I → Alloc := ![![0,2,1,0,0,2,1],![1,1,0,0,1,1,1],![1,2,2,2,1,2,2]]
def D : I → Alloc := ![![1,2,0,0,0,2,2],![1,2,0,0,1,1,0],![1,2,0,2,1,2,1]]
def E : I → Alloc := ![![0,2,0,0,1,2,2],![1,1,0,0,1,2,0],![1,2,2,0,1,2,1]]
def F : Alloc := ![1,2,0,0,1,2,0]

def pay (B : Alloc) (i j : I) := ∑ t ∈ allocation_bundle B j, u i t
def w (B : Alloc) (i : I) := pay B i i
def bad (B : Alloc) (i j : I) :=
  pay B i i < pay B i j ∧ ∀ t : G,
    pay B i i - (if B t = i then u i t else 0) <
    pay B i j - (if B t = j then u i t else 0)
def dom (B C : Alloc) := (∀ i, w C i ≤ w B i) ∧ ∃ i, w C i < w B i
def test (i : I) (B : Alloc) :=
  (∃ l, -9 ≤ pay B i l) ∧
  (-9 ≤ w B i → -5 < w B (j i) → -5 < w B (k i) →
    dom (D i) B ∨ dom (E i) B ∨ bad B i (j i))

theorem check (B : Alloc) (i : I) : test i B ∧ ¬ dom B F := by
  have t : ∀ l r s x y z d : I,
      (∀ a, test a ![l,r,s,x,y,z,d]) ∧ ¬ dom ![l,r,s,x,y,z,d] F := by
    unfold test dom bad
    decide +kernel
  have eq : B = ![B 0,B 1,B 2,B 3,B 4,B 5,B 6] := by funext x; fin_cases x <;> rfl
  rw [eq]
  obtain ⟨h,e⟩ := t (B 0) (B 1) (B 2) (B 3) (B 4) (B 5) (B 6)
  exact ⟨h i,e⟩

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


theorem fairOf (B : Alloc) (h : ∀ i j, ¬ bad B i j) : fair v B := by
  intro i j
  by_contra! f
  exact h i j (ok B i j f)


theorem blocked (i : I) (B : Alloc) (p : efficient v B) (f : fair v B) (t : -9 ≤ value v B i i) :
    value v B (j i) (j i) ≤ -5 ∨ value v B (k i) (k i) ≤ -5 := by
  rw [cv] at t
  rw [cv,cv]
  norm_cast at t ⊢
  by_contra! h
  rcases (check B i).1.2 t h.1 h.2 with e|e|g
  · exact (po B).mp p _ e
  · exact (po B).mp p _ e
  have z := badOf B i (j i) g
  rcases f i (j i) with r|⟨x,m,r⟩
  · exact z.1.not_ge r
  exact (z.2 x m).not_ge r

end MannaMiniBlock
open MannaMiniBlock

theorem mixed_manna_minimax_cutoff_obstruction :
    ∃ (v : Fin 3 → Fin 7 → ℝ) (F : Fin 7 → Fin 3),
      MixedManna.efficient v F ∧ MixedManna.fair v F ∧
      (∀ i, -5 ≤ MixedManna.value v F i i) ∧
      ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
        (∀ B, ∃ l, -9 ≤ MixedManna.value v B i l) ∧
        (∃ P, ∀ l, MixedManna.value v P i l ≤ -9) ∧
        (∃ X, MixedManna.value v X i i = -9 ∧ MixedManna.value v X j j = -5 ∧
          MannaSplit.fails v X j k) ∧
        (∃ Y, MixedManna.value v Y i i = -9 ∧ MixedManna.value v Y k k = -5 ∧
          MannaSplit.fails v Y k j) ∧
        ∀ B, MixedManna.efficient v B → MixedManna.fair v B → -9 ≤ MixedManna.value v B i i →
          MixedManna.value v B j j ≤ -5 ∨ MixedManna.value v B k k ≤ -5 := by
  refine ⟨v,F,(po F).mpr (fun B => (check B 0).2),fairOf F ?_,?_,?_⟩
  · unfold bad; decide +kernel
  · have c : ∀ i, -5 ≤ w F i := by decide +kernel
    intro i
    rw [cv]
    norm_cast
    exact c i
  have data : ∀ i : I, i ≠ j i ∧ j i ≠ k i ∧ k i ≠ i ∧
      (∀ l, pay (P i) i l ≤ -9) ∧
      w (X i) i = -9 ∧ w (X i) (j i) = -5 ∧ bad (X i) (j i) (k i) ∧
      w (Y i) i = -9 ∧ w (Y i) (k i) = -5 ∧ bad (Y i) (k i) (j i) := by
    unfold bad
    decide +kernel
  intro i
  obtain ⟨l,r,s,p,x,y,g,z,a,b⟩ := data i
  refine ⟨j i,k i,l,r,s,?_,⟨P i,?_⟩,⟨X i,?_,?_,badOf _ _ _ g⟩,
    ⟨Y i,?_,?_,badOf _ _ _ b⟩,blocked i⟩
  · intro B
    obtain ⟨h,u⟩ := (check B i).1.1
    exact ⟨h,by rw [cv]; exact_mod_cast u⟩
  · intro h; rw [cv]; exact_mod_cast p h
  · rw [cv]; unfold w at x; exact_mod_cast x
  · rw [cv]; unfold w at y; exact_mod_cast y
  · rw [cv]; unfold w at z; exact_mod_cast z
  rw [cv]; unfold w at a; exact_mod_cast a
