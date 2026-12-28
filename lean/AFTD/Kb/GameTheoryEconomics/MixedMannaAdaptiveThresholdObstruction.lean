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
# mixed_manna_adaptive_threshold_obstruction

Topic: fair_division   Node: a847665543d4

Provenance: original. Related work: OP-13, arXiv:1807.10684. IN-3265, J-3228, experiments 87972, 87997, 87999, 88000, 88001, 88004 and 88022. Tests whether a mixed_manna_first_step witness can beat the utility of every efficient failure from 1 to 0 with the center utility floor raised to that of the candidate and strict improvement for agent 0.

There exist real additive valuation rows v of type Fin 3 → Fin 9 → ℝ, a four-corner family A of type MannaWindow.Corners 9, and two allocations C and E each of type Fin 9 → Fin 3, satisfying all of the following. Write Uᵢ(X) for MixedManna.value v X i i, a real number for i in Fin 3. The residual square condition MannaBuyer.residual v 0 1 A holds with moving good 0 and moving chore 1. We have U₀(A false false) = −12, U₁(A true true) = −506 and U₂(A false false) = −152. Allocation C satisfies MixedManna.efficient v C and MannaSplit.fails v C 1 0 and its own utilities in agent order are (1,−67,−85). Allocation E satisfies MixedManna.efficient v E and MixedManna.fair v E and its own utilities are (2,−67,−88). Moreover, for every allocation B of type Fin 9 → Fin 3, if MixedManna.efficient v B, −12 < U₀(B), −506 ≤ U₁(B) and −152 ≤ U₂(B), then one of two alternatives holds. The first has −67 < U₁(B), U₂(B) ≤ −116 and MannaSplit.fails v B 2 1. The second asserts that there exists an allocation D of type Fin 9 → Fin 3 with MixedManna.efficient v D, −12 < U₀(D), U₁(B) ≤ U₁(D), U₁(D) ≤ −67, U₂(B) ≤ U₂(D) and MannaSplit.fails v D 1 0. Here MixedManna.efficient means Pareto optimal among complete integral assignments, MixedManna.fair means EF1, and MannaSplit.fails refers to failure of the indicated ordered EF1 comparison.
-/

namespace MannaAdaptiveBlock
open Finset MannaBuyer MannaWindow MixedManna MannaSplit
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3500

abbrev I := Fin 3
abbrev G := Fin 9
abbrev Alloc := G → I
abbrev J := Fin 12
def u : I → G → ℤ := ![![601,-538,-85,-12,-49,13,-39,-35,-200],
  ![550,-538,-93,-51,-86,32,-32,-35,-142],![601,-538,-57,-328,-28,32,-32,-35,-63]]
noncomputable def v (i : I) (t : G) : ℝ := u i t
def a : Corners 9 := fun r s => ![if r then 0 else 2,if s then 1 else 2,2,0,2,1,2,2,2]
def b : G → Bool := ![true,false,false,false,false,true,false,false,false]
def E : Alloc := ![0,0,2,0,0,2,1,1,2]
def W : J → Alloc :=
  ![![2,2,2,0,2,0,1,1,2], ![2,2,2,1,2,2,1,1,2], ![2,2,1,0,2,0,1,1,2],
    ![2,2,2,1,1,2,1,1,2], ![2,2,2,0,2,0,1,1,1], ![2,2,1,1,2,2,1,1,2],
    ![2,2,2,1,2,2,1,1,1], ![2,2,1,1,1,2,1,1,2], ![2,2,1,0,2,0,1,1,1],
    ![2,2,2,1,1,2,1,1,1], ![2,2,1,1,2,2,1,1,1], ![2,2,1,1,1,2,1,1,1]]
def T : I → Alloc := ![![0,0,2,0,2,2,1,0,2], ![0,0,2,0,2,1,1,0,2], ![0,0,2,0,2,1,1,1,2]]

def pay (B : Alloc) (i j : I) := ∑ t ∈ allocation_bundle B j, u i t
def w (B : Alloc) (i : I) := pay B i i
def bad (B : Alloc) (i j : I) :=
  pay B i i < pay B i j ∧ ∀ t : G,
    pay B i i - (if B t = i then u i t else 0) <
    pay B i j - (if B t = j then u i t else 0)
def dom (B C : Alloc) := (∀ i, w C i ≤ w B i) ∧ ∃ i, w C i < w B i

def covered (x y z : ℤ) (k : J) :=
  y ≤ w (W k) 1 ∧ z ≤ w (W k) 2 ∧
    (w (W k) 1 ≤ y → w (W k) 2 ≤ z → x ≤ w (W k) 0)
def test (B : Alloc) (x y z : ℤ) : Prop :=
  -12 < x → -152 ≤ z → -506 ≤ y →
    (-67 < y → z ≤ -116 ∧ (bad B 2 1 ∨ ∃ i, dom (T i) B)) ∧
    (y ≤ -67 → ∃ k, covered x y z k) ∧
    (2 ≤ x → -67 ≤ y → -88 ≤ z → x = 2 ∧ y = -67 ∧ z = -88)

def total (i : I) (p q r s t d e f g : I) : ℤ :=
  (if p = i then u i 0 else 0) + (if q = i then u i 1 else 0) +
  (if r = i then u i 2 else 0) + (if s = i then u i 3 else 0) +
  (if t = i then u i 4 else 0) + (if d = i then u i 5 else 0) +
  (if e = i then u i 6 else 0) + (if f = i then u i 7 else 0) +
  (if g = i then u i 8 else 0)
def pass (p : I) :=
  ∀ q r s t d e f g : I,
    test ![p,q,r,s,t,d,e,f,g] (total 0 p q r s t d e f g)
      (total 1 p q r s t d e f g) (total 2 p q r s t d e f g)
theorem check0 : pass 0 := by
  unfold pass test bad dom covered
  decide +kernel
theorem check1 : pass 1 := by
  unfold pass test bad dom covered
  decide +kernel
theorem check2 : pass 2 := by
  unfold pass test bad dom covered
  decide +kernel

theorem check (B : Alloc) : test B (w B 0) (w B 1) (w B 2) := by
  have eq : ![B 0,B 1,B 2,B 3,B 4,B 5,B 6,B 7,B 8] = B := by funext x; fin_cases x <;> rfl
  have e (i : I) : w B i = total i (B 0) (B 1) (B 2) (B 3) (B 4) (B 5) (B 6) (B 7) (B 8) := by
    simp [w,pay,allocation_bundle,sum_filter,total,Fin.sum_univ_succ,add_assoc]
  have ok : ∀ p, pass p := by
    intro p
    fin_cases p
    · exact check0
    · exact check1
    exact check2
  have t := ok (B 0) (B 1) (B 2) (B 3) (B 4) (B 5) (B 6) (B 7) (B 8)
  rw [eq] at t
  rw [e,e,e]
  exact t

theorem cv (B : Alloc) (i j : I) : value v B i j = (pay B i j : ℝ) := by
  simp [value,v,pay]
theorem cw (B : Alloc) (i : I) : value v B i i = (w B i : ℝ) := cv B i i

theorem po (B : Alloc) : efficient v B ↔ ∀ C, ¬ dom C B := by
  simp only [efficient,dom,cw,Int.cast_lt,Int.cast_le,not_exists]

theorem badOf (B : Alloc) (i j : I) (h : bad B i j) : fails v B i j := by
  refine ⟨by rw [cv,cv]; exact_mod_cast h.1,?_⟩
  intro t _
  rw [erase_value,erase_value,cv,cv]
  unfold v
  have z := h.2 t
  split_ifs at z ⊢ <;> exact_mod_cast z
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

theorem sq : residual v 0 1 a := by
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
  · rintro ⟨d,hd,_,_,h,l,_⟩
    have gd : ∀ d, a false false d = 2 →
        w (a false false) 1 ≤ w (a false false) 0 + u 0 d →
        w (a false false) 1 ≤ w (a false false) 2 - u 2 d → False := by decide +kernel
    rw [cw,cw] at h l
    unfold v at h l
    apply gd d hd
    · exact_mod_cast h
    exact_mod_cast l
  · rintro ⟨d,L,hd,debt,_,lo,_,lo',⟨_,hi,hi'⟩,_⟩
    have ch : ∀ d, a false false d = 2 → u 2 d ≤ 0 →
        w (a false false) 0 + (u 2 d - u 1 d) + u 2 d ≤ w (a false false) 1 + u 1 d →
        w (a false false) 0 + (u 2 d - u 1 d) + u 2 d ≤ w (a false false) 2 - u 2 d →
        w (a false false) 2 - u 1 d + u 2 d ≤ w (a false false) 1 + u 1 d → False :=
      by decide +kernel
    have h := (add_le_add lo (le_refl (v 2 d))).trans hi
    have h' := (add_le_add lo (le_refl (v 2 d))).trans hi'
    have l := (add_le_add lo' (le_refl (v 2 d))).trans hi
    rw [cw,cw] at h h' l
    unfold v at debt h h' l
    apply ch d hd (by exact_mod_cast debt)
    · exact_mod_cast h
    · exact_mod_cast h'
    exact_mod_cast l
  · intro h
    have ag : -u 2 1 ≤ ∑ t ∈ (univ.erase (0:G)).erase 1, |u 2 t| := by decide +kernel
    have l := h.2.2
    rw [if_neg (show ¬ v 0 0 + v 0 1 ≤ 0 by norm_num [v,u])] at l
    unfold MannaWalk.spread v at l
    exact ag.not_gt (by exact_mod_cast l)
  · rintro ⟨H,K,e,_,bound,_⟩
    have l := bound {0,1} (by decide)
    rw [sum_insert (by decide : (0:G) ∉ ({1} : Finset G)),sum_singleton] at l
    norm_num [v,u] at l
    have x : pay (a false false) 0 0 = -12 := by decide +kernel
    have y : pay (a false false) 0 1 = 13 := by decide +kernel
    rcases e with h|⟨L,hL,_,h⟩
    · rw [cv,x] at h
      norm_num at h
      linarith
    rw [cv,cv,x,y] at h
    norm_num at h
    linarith

theorem rows (i : J) :
    -12 < w (W i) 0 ∧ -506 ≤ w (W i) 1 ∧ w (W i) 1 ≤ -67 ∧ -85 ≤ w (W i) 2 ∧
    bad (W i) 1 0 ∧
    ∀ k : J, w (W i) 1 ≤ w (W k) 1 → w (W i) 2 ≤ w (W k) 2 → i = k := by
  revert i
  unfold bad
  decide +kernel

theorem eff (i : J) : efficient v (W i) := by
  obtain ⟨x,y,_,z,_,same⟩ := rows i
  apply (po _).mpr
  rintro B ⟨le,⟨j,h⟩⟩
  have l := le 0
  have m := le 1
  have r := le 2
  obtain ⟨hi,lo,_⟩ := check B (x.trans_le l) (by omega) (y.trans m)
  have low : w B 1 ≤ -67 := by
    by_contra! g
    have := (hi g).1
    omega
  obtain ⟨k,k₁,k₂,k₀⟩ := lo low
  obtain rfl := same k (m.trans k₁) (r.trans k₂)
  have h0 := k₀ m r
  fin_cases j
  · exact h0.not_gt h
  · exact k₁.not_gt h
  exact k₂.not_gt h

theorem escape : w E 0 = 2 ∧ w E 1 = -67 ∧ w E 2 = -88 := by decide +kernel
theorem good : efficient v E := by
  obtain ⟨x,y,z⟩ := escape
  apply (po _).mpr
  rintro B ⟨le,⟨j,h⟩⟩
  have l := le 0
  have m := le 1
  have r := le 2
  rw [x] at l
  rw [y] at m
  rw [z] at r
  obtain ⟨k₀,k₁,k₂⟩ := (check B (by omega) (by omega) (by omega)).2.2 l m r
  fin_cases j
  · exact (k₀.trans x.symm).le.not_gt h
  · exact (k₁.trans y.symm).le.not_gt h
  exact (k₂.trans z.symm).le.not_gt h

theorem boundary (B : Alloc) (p : efficient v B) (x : -12 < value v B 0 0)
    (y : -506 ≤ value v B 1 1) (z : -152 ≤ value v B 2 2) :
    (-67 < value v B 1 1 ∧ value v B 2 2 ≤ -116 ∧ fails v B 2 1) ∨
    ∃ D : Alloc, efficient v D ∧ -12 < value v D 0 0 ∧
      value v B 1 1 ≤ value v D 1 1 ∧ value v D 1 1 ≤ -67 ∧
      value v B 2 2 ≤ value v D 2 2 ∧ fails v D 1 0 := by
  rw [cw] at x y z
  norm_cast at x y z
  obtain ⟨hi,lo,_⟩ := check B x z y
  by_cases h : -67 < w B 1
  · left
    obtain ⟨low,r|⟨i,g⟩⟩ := hi h
    · rw [cw,cw]
      exact ⟨by exact_mod_cast h,by exact_mod_cast low,badOf _ _ _ r⟩
    exact ((po B).mp p _ g).elim
  obtain ⟨i,r,s,_⟩ := lo (not_lt.mp h)
  obtain ⟨a₀,_,a₁,_,f,_⟩ := rows i
  right
  refine ⟨W i,eff i,?_,?_,?_,?_,badOf _ _ _ f⟩
  · rw [cw]; exact_mod_cast a₀
  · rw [cw,cw]; exact_mod_cast r
  · rw [cw]; exact_mod_cast a₁
  rw [cw,cw]; exact_mod_cast s

theorem cert :
    value v (a false false) 0 0 = -12 ∧ value v (a true true) 1 1 = -506 ∧
    value v (a false false) 2 2 = -152 ∧
    value v (W 0) 0 0 = 1 ∧ value v (W 0) 1 1 = -67 ∧ value v (W 0) 2 2 = -85 ∧
    value v E 0 0 = 2 ∧ value v E 1 1 = -67 ∧ value v E 2 2 = -88 := by
  simp only [cw]
  norm_cast
end MannaAdaptiveBlock
open MannaAdaptiveBlock

theorem mixed_manna_adaptive_threshold_obstruction :
    ∃ (v : Fin 3 → Fin 9 → ℝ) (A : MannaWindow.Corners 9) (C E : Fin 9 → Fin 3),
      MannaBuyer.residual v 0 1 A ∧
      MixedManna.value v (A false false) 0 0 = -12 ∧ MixedManna.value v (A true true) 1 1 = -506 ∧
      MixedManna.value v (A false false) 2 2 = -152 ∧
      MixedManna.efficient v C ∧ MannaSplit.fails v C 1 0 ∧
      MixedManna.value v C 0 0 = 1 ∧ MixedManna.value v C 1 1 = -67 ∧ MixedManna.value v C 2 2 = -85 ∧
      MixedManna.efficient v E ∧ MixedManna.fair v E ∧
      MixedManna.value v E 0 0 = 2 ∧ MixedManna.value v E 1 1 = -67 ∧ MixedManna.value v E 2 2 = -88 ∧
      ∀ B, MixedManna.efficient v B → -12 < MixedManna.value v B 0 0 →
        -506 ≤ MixedManna.value v B 1 1 → -152 ≤ MixedManna.value v B 2 2 →
        (-67 < MixedManna.value v B 1 1 ∧ MixedManna.value v B 2 2 ≤ -116 ∧
          MannaSplit.fails v B 2 1) ∨
        ∃ D, MixedManna.efficient v D ∧ -12 < MixedManna.value v D 0 0 ∧
          MixedManna.value v B 1 1 ≤ MixedManna.value v D 1 1 ∧ MixedManna.value v D 1 1 ≤ -67 ∧
          MixedManna.value v B 2 2 ≤ MixedManna.value v D 2 2 ∧ MannaSplit.fails v D 1 0 := by
  obtain ⟨h₀,h₁,h₂,c₀,c₁,c₂,e₀,e₁,e₂⟩ := cert
  exact ⟨v,a,W 0,E,sq,h₀,h₁,h₂,eff 0,badOf _ _ _ (rows 0).2.2.2.2.1,c₀,c₁,c₂,
    good,shown,e₀,e₁,e₂,boundary⟩
