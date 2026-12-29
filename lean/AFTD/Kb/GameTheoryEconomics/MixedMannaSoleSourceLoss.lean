import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_sole_source_loss

Topic: fair_division   Node: 923c62453404

Provenance: original. Related work: OP-13, arXiv:1807.10684. IN-3298. Compare the pure chores existence theorem in arXiv:2507.09544. This tests repair with utility protection of the only failing agent, with a strict support certificate. Integer verification adapted from mixed_manna_first_step_extension_obstruction. IN-3314 resumes this construction.

There exist a real additive valuation matrix v of type Fin 3 → Fin 7 → ℝ, a real vector w of type Fin 3 → ℝ, and three complete assignments A, F, E of type Fin 7 → Fin 3. All five objects are existentially quantified. All entries of v are strictly negative, all weights strictly positive, and for every item t and agent i different from A(t) one has w(i) v(i,t) < w(A(t)) v(A(t),t). The assignment A is Pareto efficient (MixedManna.efficient). Its ordered EF1 failures (MannaSplit.fails) are exactly 2 toward 0. Agent 2 has own utility (MixedManna.value v A 2 2) equal to −13. F satisfies EF1 (MixedManna.fair) with agent 2 at −13. E satisfies EF1 and Pareto efficiency with agent 2 at −14. Every complete Pareto efficient EF1 assignment B gives agent 2 at most −14. An EF1 comparison permits deletion of at most one item total from either bundle. Efficiency refers to dominance by integral complete assignments. The integer rows and weights in the proof are witnesses for these existential quantifiers.
-/

namespace MannaOnlySource
open Finset MixedManna MannaSplit
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3000

abbrev I := Fin 3
abbrev G := Fin 7
abbrev Alloc := G → I
def u : I → G → ℤ :=
  ![![-52,-24,-17,-80,-130,-130,-130],
    ![-27,-16,-64,-25,-14,-14,-14],
    ![-9,-4,-3,-11,-100,-100,-100]]
noncomputable def v (i : I) (t : G) : ℝ := u i t
def q : I → ℤ := ![30,60,171]
def R : Alloc := ![2,2,0,1,1,1,1]
def E : Alloc := ![0,0,2,2,1,1,1]
def D : Alloc := ![0,0,0,2,1,1,1]
def T : Alloc := ![2,2,0,0,1,1,1]

def pay (B : Alloc) (i j : I) := ∑ t ∈ allocation_bundle B j, u i t
def w (B : Alloc) (i : I) := pay B i i
def bad (B : Alloc) (i j : I) :=
  pay B i i < pay B i j ∧ ∀ t : G,
    pay B i i - (if B t = i then u i t else 0) <
    pay B i j - (if B t = j then u i t else 0)
def dom (B C : Alloc) := (∀ i, w C i ≤ w B i) ∧ ∃ i, w C i < w B i
def test (B : Alloc) :=
  ¬ dom B E ∧ (-14 < w B 2 → dom D B ∨ ∃ i j, bad B i j)

theorem check (B : Alloc) : test B := by
  have t : ∀ l r s x y z d : I, test ![l,r,s,x,y,z,d] := by
    unfold test dom bad
    decide +kernel
  have eq : B = ![B 0,B 1,B 2,B 3,B 4,B 5,B 6] := by funext x; fin_cases x <;> rfl
  rw [eq]
  exact t _ _ _ _ _ _ _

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


theorem strict : ∀ t i, i ≠ R t → (q i : ℝ) * v i t < q (R t) * v (R t) t := by
  have h : ∀ t i, i ≠ R t → q i * u i t < q (R t) * u (R t) t := by decide +kernel
  intro t i ne
  unfold v
  exact_mod_cast h t i ne

theorem qp : ∀ i, 0 < (q i : ℝ) := by
  have h : ∀ i, 0 < q i := by decide
  intro i
  exact_mod_cast h i

theorem supported : efficient v R := by
  apply MannaMesh.weightsEff
  refine ⟨fun i => q i,qp,?_⟩
  intro t i
  by_cases e : i = R t
  · rw [e]
  exact (strict t i e).le

theorem iffR (i j : I) : fails v R i j ↔ i = 2 ∧ j = 0 := by
  have h : ∀ i j, bad R i j ↔ i = 2 ∧ j = 0 := by unfold bad; decide +kernel
  exact ⟨fun f => (h i j).mp (ok R i j f),fun g => badOf R i j ((h i j).mpr g)⟩

theorem fairOf (B : Alloc) (h : ∀ i j, ¬ bad B i j) : fair v B := by
  intro i j
  by_contra! f
  exact h i j (ok B i j f)

theorem limit (B : Alloc) (p : efficient v B) (f : fair v B) :
    value v B 2 2 ≤ -14 := by
  rw [cv]
  norm_cast
  by_contra! h
  rcases (check B).2 h with d|⟨i,j,g⟩
  · exact (po B).mp p D d
  have u := badOf B i j g
  rcases f i j with r|⟨x,m,r⟩
  · exact u.1.not_ge r
  exact (u.2 x m).not_ge r

end MannaOnlySource
open MannaOnlySource

theorem mixed_manna_sole_source_loss :
    ∃ (v : Fin 3 → Fin 7 → ℝ) (w : Fin 3 → ℝ) (A F E : Fin 7 → Fin 3),
      (∀ i t, v i t < 0) ∧ (∀ i, 0 < w i) ∧
      (∀ t i, i ≠ A t → w i * v i t < w (A t) * v (A t) t) ∧
      MixedManna.efficient v A ∧ (∀ i j, MannaSplit.fails v A i j ↔ i = 2 ∧ j = 0) ∧
      MixedManna.value v A 2 2 = -13 ∧
      MixedManna.fair v F ∧ MixedManna.value v F 2 2 = -13 ∧
      MixedManna.fair v E ∧ MixedManna.efficient v E ∧ MixedManna.value v E 2 2 = -14 ∧
      ∀ B, MixedManna.efficient v B → MixedManna.fair v B → MixedManna.value v B 2 2 ≤ -14 := by
  refine ⟨v,fun i => q i,R,T,E,?_,qp,strict,supported,iffR,?_,fairOf T ?_,?_,
    fairOf E ?_,(po E).mpr (fun B => (check B).1),?_,limit⟩
  · have n : ∀ i t, u i t < 0 := by decide +kernel
    intro i t
    unfold v
    exact_mod_cast n i t
  · rw [cv]; norm_cast
  · unfold bad; decide +kernel
  · rw [cv]; norm_cast
  · unfold bad; decide +kernel
  rw [cv]; norm_cast
