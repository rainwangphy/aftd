import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowOfSelectingBuyer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowOfRemaining
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallResidual
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallItems
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mixed_manna_first_step_extension_obstruction

Topic: fair_division   Node: 626057995b78

Provenance: original. Related work: OP-13, arXiv:1807.10684. IN-3265, experiments 87919, 87925, 87930, 87933 and 87940. Tests whether every possible witness of mixed_manna_first_step allows a second step preserving both leaf utilities.

There exist a real additive valuation profile v of type Fin 3 → Fin 5 → ℝ, a corner family A of type MannaWindow.Corners 5, and an allocation E of type Fin 5 → Fin 3 with the following properties. Put B = A true true. Write Uᵢ(D) for MixedManna.value v D i i. The residual condition MannaBuyer.residual v 0 1 A holds. We have U₀(A false false) = −126 and U₂(A false false) = −95. MixedManna.efficient v B holds and (U₀(B),U₁(B),U₂(B)) = (235,−460,0). For all i j in Fin 3, MannaSplit.fails v B i j if and only if i = 1 and j = 2. MixedManna.efficient v E and MixedManna.fair v E hold and (U₀(E),U₁(E),U₂(E)) = (230,−456,0). For every allocation C of type Fin 5 → Fin 3 satisfying MixedManna.efficient v C, MixedManna.fair v C and −460 ≤ U₁(C), one has U₀(C) ≤ 230. Here efficient means Pareto efficient, fair means EF1, and fails means failure of the given ordered EF1 comparison.
-/

namespace MannaStepBlock
open Finset MannaBuyer MannaWindow MixedManna MannaSplit
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3000

abbrev I := Fin 3
abbrev G := Fin 5
abbrev Alloc := G → I
def u : I → G → ℤ := ![![361,-554,-62,-5,-64],![222,-456,-117,-4,-218],
  ![361,-456,-146,-260,-81]]
noncomputable def v (i : I) (t : G) : ℝ := u i t
def a : Corners 5 := fun r s => ![if r then 0 else 2,if s then 1 else 2,0,1,0]
def b : G → Bool := ![true,false,false,false,false]
def R := a true true
def E : Alloc := ![0,1,0,0,0]
def D : Alloc := ![0,1,0,0,2]

def pay (B : Alloc) (i j : I) := ∑ t ∈ allocation_bundle B j, u i t
def w (B : Alloc) (i : I) := pay B i i
def bad (B : Alloc) (i j : I) :=
  pay B i i < pay B i j ∧ ∀ t : G,
    pay B i i - (if B t = i then u i t else 0) <
    pay B i j - (if B t = j then u i t else 0)
def dom (B C : Alloc) := (∀ i, w C i ≤ w B i) ∧ ∃ i, w C i < w B i
def test (B : Alloc) :=
  ¬ dom B R ∧ ¬ dom B E ∧
  (230 < w B 0 → -460 ≤ w B 1 → (∃ i j, bad B i j) ∨ dom D B)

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

theorem shown : fair v E := by
  have t : ∀ i j, pay E i j ≤ pay E i i ∨
      ∃ x ∈ allocation_bundle E i ∪ allocation_bundle E j,
        (∑ y ∈ (allocation_bundle E j).erase x, u i y) ≤
        ∑ y ∈ (allocation_bundle E i).erase x, u i y := by decide +kernel
  intro i j
  rcases t i j with h|⟨x,m,h⟩
  · left
    rw [cv,cv]
    exact_mod_cast h
  refine Or.inr ⟨x,m,?_⟩
  unfold v
  exact_mod_cast h

theorem blocked (B : Alloc) (p : efficient v B) (f : fair v B)
    (l : -460 ≤ value v B 1 1) : value v B 0 0 ≤ 230 := by
  rw [cv] at l ⊢
  norm_cast at l ⊢
  by_contra! r
  rcases (check B).2.2 r l with ⟨i,j,g⟩|g
  · have h := badOf B i j g
    rcases f i j with e|⟨t,m,e⟩
    · exact h.1.not_ge e
    exact (h.2 t m).not_ge e
  exact (po B).mp p _ g

theorem square : residual v 0 1 a := by
  have hp : (∀ i t, if b t then 0 ≤ u i t else u i t ≤ 0) ∧
      (∀ x y, a x y 0 = (if x then 0 else 2)) ∧
      (∀ x y, a x y 1 = (if y then 1 else 2)) ∧
      (∀ x y t, t ≠ 0 → t ≠ 1 → a x y t = a false false t) ∧
      (∀ x y t i, u i t ≤ u (a x y t) t) ∧ 0 < u 2 0 ∧ u 2 1 < 0 ∧
      bad (a false false) 0 1 ∧ bad (a false true) 1 2 ∧ bad (a true false) 2 0 ∧
      bad R 1 2 := by unfold bad; decide +kernel
  obtain ⟨sg,gg,cc,fixed,top,pg,qc,p01,p12,p20,p11⟩ := hp
  refine ⟨⟨b,?_⟩,⟨by decide,gg,cc,fixed,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i t
    have z := sg i t
    unfold v
    split_ifs at z ⊢ <;> exact_mod_cast z
  · intro x y t i
    unfold v
    exact_mod_cast top x y t i
  · unfold v
    exact_mod_cast pg
  · unfold v
    exact_mod_cast qc
  · exact ⟨badOf _ _ _ p01,Or.inr (badOf _ _ _ p12),Or.inl (badOf _ _ _ p20),
      Or.inr (Or.inl ⟨badOf _ _ _ p11,badOf _ _ _ p20⟩)⟩
  · rintro ⟨d,hd,_,_,h,l,_⟩
    have gd : ∀ d, a false false d = 2 →
        w (a false false) 1 ≤ w (a false false) 0 + u 0 d →
        w (a false false) 1 ≤ w (a false false) 2 - u 2 d → False := by decide +kernel
    rw [cv,cv] at h l
    unfold v at h l
    apply gd d hd <;> unfold w
    · exact_mod_cast h
    exact_mod_cast l
  · rintro ⟨d,L,hd,debt,_,_,_,lo,⟨_,hi,_⟩,_⟩
    have ch : ∀ d, a false false d = 2 → u 2 d ≤ 0 →
        w (a false false) 2 - u 1 d + u 2 d ≤ w (a false false) 1 + u 1 d → False :=
      by decide +kernel
    have l := (add_le_add lo (le_refl (v 2 d))).trans hi
    rw [cv,cv] at l
    unfold v at debt l
    apply ch d hd (by exact_mod_cast debt)
    unfold w
    exact_mod_cast l
  · intro h
    have ag : u 2 0 ≤ ∑ t ∈ (univ.erase (0:G)).erase 1, |u 2 t| := by decide +kernel
    have l := h.2.2
    rw [if_pos (show v 0 0 + v 0 1 ≤ 0 by norm_num [v,u])] at l
    unfold MannaWalk.spread v at l
    exact ag.not_gt (by exact_mod_cast l)
  · rintro ⟨H,K,_,e,_,bound,_⟩
    have l := bound {0,1} (by decide)
    rw [sum_insert (by decide : (0:G) ∉ ({1} : Finset G)),sum_singleton] at l
    norm_num [v,u] at l
    have x : pay (a false false) 1 0 = -335 := by decide +kernel
    have y : pay (a false false) 1 1 = -4 := by decide +kernel
    rcases e with h|⟨L,_,small,h⟩
    · rw [cv,x] at h
      norm_num at h
      linarith
    have t := small 4 (by decide)
    have wt : u 1 4 = -218 := by decide
    unfold v at t
    rw [wt] at t
    norm_num at t
    rw [cv,cv,x,y] at h
    norm_num at h
    linarith

theorem cert :
    value v (a false false) 0 0 = -126 ∧ value v (a false false) 2 2 = -95 ∧
    value v R 0 0 = 235 ∧ value v R 1 1 = -460 ∧ value v R 2 2 = 0 ∧
    value v E 0 0 = 230 ∧ value v E 1 1 = -456 ∧ value v E 2 2 = 0 := by
  simp only [cv]
  norm_cast
end MannaStepBlock

open MannaStepBlock

theorem mixed_manna_first_step_extension_obstruction :
    ∃ (v : Fin 3 → Fin 5 → ℝ) (A : MannaWindow.Corners 5) (E : Fin 5 → Fin 3),
      let B := A true true
      MannaBuyer.residual v 0 1 A ∧
      MixedManna.value v (A false false) 0 0 = -126 ∧ MixedManna.value v (A false false) 2 2 = -95 ∧
      MixedManna.efficient v B ∧
      MixedManna.value v B 0 0 = 235 ∧ MixedManna.value v B 1 1 = -460 ∧
      MixedManna.value v B 2 2 = 0 ∧
      (∀ i j, MannaSplit.fails v B i j ↔ i = 1 ∧ j = 2) ∧
      MixedManna.efficient v E ∧ MixedManna.fair v E ∧
      MixedManna.value v E 0 0 = 230 ∧ MixedManna.value v E 1 1 = -456 ∧ MixedManna.value v E 2 2 = 0 ∧
      ∀ C, MixedManna.efficient v C → MixedManna.fair v C → -460 ≤ MixedManna.value v C 1 1 →
        MixedManna.value v C 0 0 ≤ 230 := by
  obtain ⟨h₀,h₂,r₀,r₁,r₂,e₀,e₁,e₂⟩ := cert
  refine ⟨v,a,E,square,h₀,h₂,(po R).mpr (fun B => (check B).1),r₀,r₁,r₂,?_,
    (po E).mpr (fun B => (check B).2.1),shown,e₀,e₁,e₂,blocked⟩
  have t : ∀ i j, bad R i j ↔ i = 1 ∧ j = 2 := by unfold bad; decide +kernel
  exact fun i j => ⟨fun f => (t i j).mp (ok _ i j f),fun h => badOf R i j ((t i j).mpr h)⟩
