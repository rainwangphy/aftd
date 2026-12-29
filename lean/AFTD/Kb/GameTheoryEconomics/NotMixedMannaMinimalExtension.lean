import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowOfSelectingBuyer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowOfRemaining
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallItems
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallResidual
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowPayer
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary

/-!
# not_mixed_manna_minimal_extension

Topic: fair_division   Node: 5bbef0638bc8

Provenance: original. Related work: OP-13, arXiv:1807.10684. IN-3265, experiments 87919, 87930, 87933, 87958 and 88036. The second step can fail at an arbitrary first point. Test leaf-minimal first points instead.

The following entire universal assertion is false. For every natural number m, every additive profile v of type Fin 3 → Fin m → ℝ, every g c of type Fin m and every corner family A of type MannaWindow.Corners m, assume MannaBuyer.residual v g c A with all four exclusions. Write Uᵢ(D) for MixedManna.value v D i i. An assignment has type Fin m → Fin 3. First B means MixedManna.efficient v B and U₀(A false false) < U₀(B), U₁(A true true) ≤ U₁(B), U₂(A false false) ≤ U₂(B), and for every i j in Fin 3, MannaSplit.fails v B i j implies j = 2. Minimal B means that for every assignment D with First D, if U₀(D) ≤ U₀(B) and U₁(D) ≤ U₁(B), then U₀(B) ≤ U₀(D) and U₁(B) ≤ U₁(D). For every assignment B satisfying First B and Minimal B, either MixedManna.fair v B holds or there exist an assignment C and an i in Fin 3 satisfying MannaSplit.fails v B i 2, MixedManna.efficient v C, MixedManna.fair v C, U₀(B) ≤ U₀(C), U₁(B) ≤ U₁(C), Uᵢ(B) < Uᵢ(C) and U₂(A true false) ≤ U₂(C). Here fair means EF1, fails means failure of the ordered EF1 comparison, and efficiency is integral Pareto efficiency.
-/

namespace MannaMinBlock
open Finset MannaBuyer MannaWindow MixedManna MannaSplit
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3000

abbrev I := Fin 3
abbrev G := Fin 6
abbrev Alloc := G → I
def u : I → G → ℤ := ![![185,-383,248,-517,38,-43],
  ![166,-372,193,-284,72,-73],![185,-372,248,-279,6,-148]]
noncomputable def v (i : I) (t : G) : ℝ := u i t
def a : Corners 6 := fun r s => ![if r then 0 else 2,if s then 1 else 2,2,2,1,0]
def b : G → Bool := ![true,false,true,false,true,false]
def R : Alloc := ![0,0,0,1,1,1]
def E : Alloc := ![0,0,0,1,2,0]
def D : Alloc := ![0,2,2,1,1,0]

def pay (B : Alloc) (i j : I) := ∑ t ∈ allocation_bundle B j, u i t
def w (B : Alloc) (i : I) := pay B i i
def bad (B : Alloc) (i j : I) :=
  pay B i i < pay B i j ∧ ∀ t : G,
    pay B i i - (if B t = i then u i t else 0) <
    pay B i j - (if B t = j then u i t else 0)
def dom (B C : Alloc) := (∀ i, w C i ≤ w B i) ∧ ∃ i, w C i < w B i
def test (B : Alloc) :=
  ¬ dom B R ∧
  (-43 < w B 0 → w B 0 ≤ 50 → -300 ≤ w B 1 → w B 1 ≤ -285 → -218 ≤ w B 2 →
    (w B 0 = 50 ∧ w B 1 = -285) ∨ dom E B ∨ bad B 1 0 ∨ bad B 2 0) ∧
  (50 ≤ w B 0 → -285 ≤ w B 1 → dom D B ∨ bad B 2 0 ∨ bad B 1 0 ∨ bad B 1 2) ∧
  (0 ≤ w B 0 → 0 ≤ w B 1 → w B 2 < 0)

theorem check (B : Alloc) : test B := by
  have t : ∀ l r s x y z : I, test ![l,r,s,x,y,z] := by
    unfold test dom bad
    decide +kernel
  have eq : B = ![B 0,B 1,B 2,B 3,B 4,B 5] := by funext x; fin_cases x <;> rfl
  rw [eq]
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

end MannaMinBlock

namespace MannaMinBlock
open Finset MannaBuyer MannaWindow MixedManna MannaSplit
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3000
theorem square : residual v 0 1 a := by
  have hp : (∀ i t, if b t then 0 ≤ u i t else u i t ≤ 0) ∧
      (∀ x y, a x y 0 = (if x then 0 else 2)) ∧
      (∀ x y, a x y 1 = (if y then 1 else 2)) ∧
      (∀ x y t, t ≠ 0 → t ≠ 1 → a x y t = a false false t) ∧
      (∀ x y t i, u i t ≤ u (a x y t) t) ∧ 0 < u 2 0 ∧ u 2 1 < 0 ∧
      bad (a false false) 0 1 ∧ bad (a false true) 1 2 ∧ bad (a true false) 2 0 ∧
      bad (a true true) 1 0 := by unfold bad; decide +kernel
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
      Or.inl (badOf _ _ _ p11)⟩
  · rintro ⟨d,hd,pd,_,h,l,_⟩
    have gd : ∀ d, a false false d = 2 → u 2 d ≤ u 2 0 →
        w (a false false) 1 ≤ w (a false false) 0 + u 0 d →
        w (a false false) 1 ≤ w (a false false) 2 - u 2 d → False := by decide +kernel
    rw [cv,cv] at h l
    unfold v at h l
    unfold v at pd
    apply gd d hd (by exact_mod_cast pd) <;> unfold w
    · exact_mod_cast h
    exact_mod_cast l
  · rintro ⟨d,L,hd,debt,_,_,_,lo,_,tail⟩
    obtain ⟨e,he⟩ := tail 0
    have hi : L ≤ 0 := he.trans (sum_nonpos (fun t _ => min_le_left _ _))
    have ch : ∀ d, a false false d = 2 → u 2 d ≤ 0 →
        0 < w (a false false) 2 - u 1 d := by decide +kernel
    have h := lo.trans hi
    rw [cv] at h
    unfold v at debt h
    apply (ch d hd (by exact_mod_cast debt)).not_ge
    unfold w
    exact_mod_cast h
  · intro h
    have ag : u 2 0 ≤ ∑ t ∈ (univ.erase (0:G)).erase 1, |u 2 t| := by decide +kernel
    have l := h.2.2
    rw [if_pos (show v 0 0 + v 0 1 ≤ 0 by norm_num [v,u])] at l
    unfold MannaWalk.spread v at l
    exact ag.not_gt (by exact_mod_cast l)
  · rintro ⟨H,K,_,_,_,_,z⟩
    have l := z {1,2} (by decide) (by decide)
    rw [sum_insert (by decide : (1:G) ∉ ({2} : Finset G)),sum_singleton,cv] at l
    have x : pay (a false false) 2 2 = -218 := by decide +kernel
    rw [x] at l
    have num : u 2 1 + u 2 2 = -124 := by decide +kernel
    unfold v at l
    rw [← Int.cast_add,num] at l
    norm_num at l

theorem cert : value v (a false false) 0 0 = -43 ∧ value v (a true true) 1 1 = -300 ∧
    value v (a false false) 2 2 = -218 ∧ value v R 0 0 = 50 ∧
    value v R 1 1 = -285 ∧ value v R 2 2 = 0 := by
  simp only [cv]
  norm_cast

end MannaMinBlock

namespace MannaMinBlock
open Finset MannaBuyer MannaWindow MixedManna MannaSplit

theorem rules (i j : I) : fails v R i j ↔ i = 1 ∧ j = 2 := by
  have t : ∀ i j, bad R i j ↔ i = 1 ∧ j = 2 := by unfold bad; decide +kernel
  exact ⟨fun f => (t i j).mp (ok _ i j f),fun h => badOf R i j ((t i j).mpr h)⟩

theorem minimal (B : Alloc) (poB : efficient v B) (x : -43 < value v B 0 0)
    (y : -300 ≤ value v B 1 1) (z : -218 ≤ value v B 2 2)
    (fl : ∀ i j, fails v B i j → j = 2)
    (l : value v B 0 0 ≤ 50) (r : value v B 1 1 ≤ -285) :
    50 ≤ value v B 0 0 ∧ -285 ≤ value v B 1 1 := by
  simp only [cv] at x y z l r ⊢
  norm_cast at x y z l r ⊢
  rcases (check B).2.1 x l y r z with e|d|f|f
  · exact ⟨e.1.ge,e.2.ge⟩
  · exact ((po B).mp poB E d).elim
  · exact (show (0:I) ≠ 2 by decide) (fl _ _ (badOf _ _ _ f)) |>.elim
  exact (show (0:I) ≠ 2 by decide) (fl _ _ (badOf _ _ _ f)) |>.elim

theorem rulesOut (B : Alloc) (f : fair v B) (i j : I) (h : bad B i j) : False := by
  have q := badOf B i j h
  rcases f i j with e|⟨d,m,e⟩
  · exact q.1.not_ge e
  exact (q.2 d m).not_ge e

theorem blocked (B : Alloc) (p : efficient v B) (f : fair v B)
    (l : 50 ≤ value v B 0 0) (r : -285 ≤ value v B 1 1) : False := by
  rw [cv] at l r
  norm_cast at l r
  rcases (check B).2.2.1 l r with d|g|g|g
  · exact (po B).mp p D d
  · exact rulesOut B f _ _ g
  · exact rulesOut B f _ _ g
  exact rulesOut B f _ _ g

theorem negative (B : Alloc) (p : ∀ i, 0 ≤ value v B i i) : False := by
  simp only [cv] at p
  norm_cast at p
  exact ((check B).2.2.2 (p 0) (p 1)).not_ge (p 2)

end MannaMinBlock

open MannaMinBlock

theorem not_mixed_manna_minimal_extension :
    ¬ (∀ (m : ℕ) (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : MannaWindow.Corners m),
      MannaBuyer.residual v g c A →
      let First : (Fin m → Fin 3) → Prop := fun B =>
        MixedManna.efficient v B ∧
        MixedManna.value v (A false false) 0 0 < MixedManna.value v B 0 0 ∧
        MixedManna.value v (A true true) 1 1 ≤ MixedManna.value v B 1 1 ∧
        MixedManna.value v (A false false) 2 2 ≤ MixedManna.value v B 2 2 ∧
        ∀ i j, MannaSplit.fails v B i j → j = 2
      let Minimal : (Fin m → Fin 3) → Prop := fun B =>
        ∀ D, First D → MixedManna.value v D 0 0 ≤ MixedManna.value v B 0 0 →
          MixedManna.value v D 1 1 ≤ MixedManna.value v B 1 1 →
          MixedManna.value v B 0 0 ≤ MixedManna.value v D 0 0 ∧
          MixedManna.value v B 1 1 ≤ MixedManna.value v D 1 1
      ∀ B, First B → Minimal B → MixedManna.fair v B ∨
        ∃ (C : Fin m → Fin 3) (i : Fin 3), MannaSplit.fails v B i 2 ∧
          MixedManna.efficient v C ∧ MixedManna.fair v C ∧
          MixedManna.value v B 0 0 ≤ MixedManna.value v C 0 0 ∧
          MixedManna.value v B 1 1 ≤ MixedManna.value v C 1 1 ∧
          MixedManna.value v B i i < MixedManna.value v C i i ∧
          MixedManna.value v (A true false) 2 2 ≤ MixedManna.value v C 2 2) := by
  intro h
  obtain ⟨h₀,h₁,h₂,r₀,r₁,r₂⟩ := cert
  specialize h 6 v 0 1 a square
  dsimp only at h
  specialize h R
  rw [h₀,h₁,h₂,r₀,r₁,r₂] at h
  rcases h ⟨(po R).mpr (fun B => (check B).1),by norm_num,by norm_num,by norm_num,
    fun i j q => ((rules i j).mp q).2⟩
    (fun B z => minimal B z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) with f|⟨B,i,_,e,f,l,r,_⟩
  · exact rulesOut R f _ _ (ok _ _ _ ((rules 1 2).mpr ⟨rfl,rfl⟩))
  exact blocked B e f l r
