import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaQualifiedEndpoint
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimaxFrontier
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_initial_incoming

Topic: fair_division   Node: 18199839cd57

Provenance: original. Related work: IN-3314. Step toward ef1_po_mixed_manna_three_agents, OP-13, arXiv:1807.10684. Reuse the opposite-failure crossing and the minimax frontier from mixed_manna_opposite_violations and mixed_manna_minimax_frontier.

There exist a profile v of type Fin 3 → Fin 5 → ℝ and two complete assignments A,D of type Fin 5 → Fin 3 satisfying all eight requirements below. The valuation rows have weakly common signs (MannaCycle.same v). There is no assignment B for which every i has nonnegative own utility MannaBoundary.own v i B. Let t be the actual utility MannaBoundary.own v 1 A. Every partition has a bundle worth at least t to 1 (MannaGuarantee.covers v 1 t). For every l, MixedManna.value v D 1 l is at most t. The assignment A belongs to the minimax frontier (MannaGuarantee.edge v 1 0 2 t A). There is an EF1 failure from 1 to 0 (MannaSplit.fails v A 1 0). Some B is a strict endpoint (MannaSweep.endpoint v 1 0 2 A B). Every B that is a strict endpoint in this same sense has an EF1 failure from 2 to 1 (MannaSplit.fails v B 2 1).
-/

namespace MannaIncoming
open Finset MixedManna MannaSplit MannaBoundary MannaGuarantee MannaSweep
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3000
abbrev I := Fin 3
abbrev G := Fin 5
abbrev Alloc := G → I
def u : I → G → ℤ :=
  ![![34,-62,32,-61,-23],![28,-8,55,-105,-194],![120,-202,4,-384,-2]]
noncomputable def v (i : I) (t : G) : ℝ := u i t
def A : Alloc := ![2,1,0,2,2]
def E : Alloc := ![0,2,0,0,2]
def W : Alloc := ![0,1,1,2,0]
def D : Alloc := ![2,1,2,2,0]

def pay (B : Alloc) (i j : I) := ∑ t ∈ allocation_bundle B j, u i t
def w (B : Alloc) (i : I) := pay B i i
def bad (B : Alloc) (i j : I) :=
  pay B i i < pay B i j ∧ ∀ t : G,
    pay B i i - (if B t = i then u i t else 0) <
    pay B i j - (if B t = j then u i t else 0)
def dom (B C : Alloc) := (∀ i, w C i ≤ w B i) ∧ ∃ i, w C i < w B i

def test (B : Alloc) :=
  (¬ ∀ i, 0 ≤ w B i) ∧
  (∃ l, w A 1 ≤ pay B 1 l) ∧
  (¬ dom B A) ∧
  (w A 1 ≤ w B 1 →
    (bad B 0 2 → w B 0 < w A 0) ∧ (bad B 2 0 → w B 2 < w A 2) ∧
    (w A 0 ≤ w B 0 → w A 2 ≤ w B 2 → w B 0 ≤ w A 0 ∧ w B 2 ≤ w A 2)) ∧
  (w A 1 < w B 1 →
    (bad B 2 0 → w B 2 < w E 2) ∧
    (w W 2 < w B 2 → w E 0 ≤ w B 0 → w E 2 ≤ w B 2 ∨ w E 0 < w B 0 → bad B 2 1))

theorem check (B : Alloc) : test B := by
  have t : ∀ l r s x y : I, test ![l,r,s,x,y] := by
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
  let σ : G → Bool := ![true,false,true,false,false]
  have h : ∀ i x, if σ x then 0 ≤ u i x else u i x ≤ 0 := by
    unfold σ
    decide +kernel
  exact ⟨σ,fun i x => by simpa [v] using h i x⟩

theorem nonneg : ¬ ∃ B, ∀ i, 0 ≤ own v i B := by
  rintro ⟨B,h⟩
  exact (check B).1 (fun i => by simpa [own,cv,w] using h i)

theorem initial : edge v 1 0 2 (own v 1 A) A := by
  have l (B : Alloc) (h : own v 1 A ≤ own v 1 B) :=
    (check B).2.2.2.1 (by simpa [own,cv,w] using h)
  refine ⟨⟨le_rfl,?_,?_⟩,(po A).mpr (fun B => (check B).2.2.1),?_⟩
  · intro B b f
    simpa [own,cv,w] using (l B b).1 (ok B _ _ f)
  · intro B b f
    simpa [own,cv,w] using (l B b).2.1 (ok B _ _ f)
  intro B b x y
  simpa [own,cv,w] using (l B b).2.2 (by simpa [own,cv,w] using x) (by simpa [own,cv,w] using y)

theorem step (B : Alloc) (e : endpoint v 1 0 2 A B) : fails v B 2 1 := by
  have r : region v 1 0 2 A E := by
    refine ⟨?_,?_⟩
    · simp only [own,cv,Int.cast_lt]; decide +kernel
    intro C f c
    have l := (check C).2.2.2.2 (by simpa [own,cv,w] using c)
    simpa [own,cv,w] using l.1 (ok C _ _ f)
  have y := e.1.2 W (badOf _ _ _ (by unfold bad; decide +kernel))
    (by simp only [own,cv,Int.cast_lt]; decide +kernel)
  have m := e.2.2 E r
  apply badOf
  have q := (check B).2.2.2.2 (by simpa [own,cv,w] using e.1.1)
  apply q.2 (by simpa [own,cv,w] using y) (by simpa [own,cv,w] using m.1)
  rcases m.1.eq_or_lt with h|h
  · exact Or.inl (by simpa [own,cv,w] using m.2 h.ge)
  exact Or.inr (by simpa [own,cv,w] using h)

end MannaIncoming

open MannaIncoming

theorem mixed_manna_initial_incoming :
    ∃ (v : Fin 3 → Fin 5 → ℝ) (A D : Fin 5 → Fin 3),
      MannaCycle.same v ∧ (¬ ∃ B, ∀ i, 0 ≤ MannaBoundary.own v i B) ∧
      MannaGuarantee.covers v 1 (MannaBoundary.own v 1 A) ∧
      (∀ l, MixedManna.value v D 1 l ≤ MannaBoundary.own v 1 A) ∧
      MannaGuarantee.edge v 1 0 2 (MannaBoundary.own v 1 A) A ∧ MannaSplit.fails v A 1 0 ∧
      (∃ B, MannaSweep.endpoint v 1 0 2 A B) ∧
      ∀ B, MannaSweep.endpoint v 1 0 2 A B → MannaSplit.fails v B 2 1 := by
  have f := badOf A 1 0 (by unfold bad; decide +kernel)
  refine ⟨v,A,D,sign,nonneg,?_,?_,initial,f,
    MannaSweep.existsEnd (by decide : (0 : I) ≠ 2) (by decide : (2 : I) ≠ 1)
      ⟨f,fun B g h => initial.1.2.2 B h.le g⟩,step⟩
  · intro B
    simpa [MannaBoundary.own,cv,w] using (check B).2.1
  simp only [MannaBoundary.own,cv,Int.cast_le]
  decide +kernel
