import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowOfBundlePrices
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary

/-!
# mixed_manna_price_window_static_prices

Topic: fair_division   Node: 478897e1326a

Provenance: helper lemma. OP-13, arXiv:1807.10684. Counterexample to fixed prices in the bundle-price approach to mixed_manna_price_window. Experiments 85370, 85384 and 85386, starting from the chooser instances in 83746.

The seven-item price square with 00 owners 2210020 and rows (237,−210,2,22,−26,−97,−26), (210,−203,14,21,−261,−184,−253), (237,−203,5,6,−34,−88,−39) satisfies the price window hypotheses. All bids are nonzero, with strictly maximizing owners for every fixed item. There is an EF1 Pareto-efficient assignment meeting the own utility floors from 00, 11 and 10. Yet the following procedure fails for every choice of one buyer k. Price every item by the larger bid of the other two agents. The buyer's weakly preferred bundles must cost at least its own price, with strict inequality on strict preference, and every item left over must go to a maximizing bidder among the other two. No such assignment meets both the three utility floors and EF1 at these common prices.
-/

set_option maxRecDepth 14000
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 3000
namespace MannaStatic
open Finset MixedManna MannaSplit MannaWindow
abbrev I := Fin 3
abbrev G := Fin 7
abbrev Alloc := G → I
def u : I → G → ℤ :=
  ![![237,-210,2,22,-26,-97,-26],![210,-203,14,21,-261,-184,-253],![237,-203,5,6,-34,-88,-39]]
def q : I → G → ℤ :=
  ![![237,-203,14,21,-34,-88,-39],![237,-203,5,22,-26,-88,-26],![237,-203,14,22,-26,-97,-26]]
def a : Corners 7 := fun r s => ![if r then 0 else 2,if s then 1 else 2,1,0,0,2,0]
def e : Alloc := ![0,1,1,1,0,0,0]
def p : G → ℤ := ![23,-19,4,4,-4,-4,-4]
noncomputable def v (i : I) (t : G) : ℝ := u i t
noncomputable def price (k : I) (t : G) : ℝ := q k t
def cut (k : I) : List (Finset G) :=
  if k = 0 then [{6},{0,1,6},{0,1,2,6},{0,1,3,4},{0,1,3,4,6}]
  else if k = 1 then [{3},{1,2,3}]
  else [{5},{2,5},{4,5},{0,1,5}]

def pay (r : G → ℤ) (B : Alloc) (i : I) := ∑ t ∈ allocation_bundle B i, r t
def bad (r : G → ℤ) (B : Alloc) (i j : I) :=
  pay r B i < pay r B j ∧ ∀ t : G,
    pay r B i - (if B t = i then r t else 0) < pay r B j - (if B t = j then r t else 0)
def need (r : G → ℤ) (B : Alloc) (i : I) (S : Finset G) :=
  (pay (u i) B i ≤ ∑ t ∈ S, u i t → pay r B i ≤ ∑ t ∈ S, r t) ∧
  (pay (u i) B i < ∑ t ∈ S, u i t → pay r B i < ∑ t ∈ S, r t)

def block (k : I) (B : Alloc) :=
  (∀ t, B t = k ∨ u (B t) t = q k t) →
  -30 ≤ pay (u 0) B 0 → -189 ≤ pay (u 1) B 1 → -291 ≤ pay (u 2) B 2 →
  (∀ S ∈ cut k, need (q k) B k S) → ∃ i j, bad (q k) B i j

theorem c0 : ∀ r s t z d f g : I, block 0 ![r,s,t,z,d,f,g] := by
  unfold block need bad
  decide +kernel
theorem c1 : ∀ r s t z d f g : I, block 1 ![r,s,t,z,d,f,g] := by
  unfold block need bad
  decide +kernel
theorem c2 : ∀ r s t z d f g : I, block 2 ![r,s,t,z,d,f,g] := by
  unfold block need bad
  decide +kernel
theorem checks (k : I) (B : Alloc) : block k B := by
  have h : B = ![B 0,B 1,B 2,B 3,B 4,B 5,B 6] := by funext i; fin_cases i <;> rfl
  rw [h]
  fin_cases k
  · exact c0 _ _ _ _ _ _ _
  · exact c1 _ _ _ _ _ _ _
  exact c2 _ _ _ _ _ _ _

theorem badOf (w : I → G → ℝ) (r : G → ℤ) (B : Alloc) (i j : I)
    (eq : ∀ t, w i t = (r t : ℝ)) (h : bad r B i j) : fails w B i j := by
  have conv (k) : value w B i k = (pay r B k : ℝ) := by simp [value,pay,eq]
  refine ⟨by rw [conv,conv]; exact_mod_cast h.1,?_⟩
  intro t _
  rw [erase_value,erase_value,conv,conv,eq]
  have z := h.2 t
  split_ifs at z ⊢ <;> exact_mod_cast z

theorem signed : rescue v a := by
  have lo : pay (u 0) (a false false) 0 ≤ pay (u 0) e 0 ∧
      pay (u 1) (a true true) 1 ≤ pay (u 1) e 1 ∧
      pay (u 2) (a true false) 2 ≤ pay (u 2) e 2 := by decide +kernel
  have cv (B : Alloc) (i) : value v B i i = (pay (u i) B i : ℝ) := by simp [value,v,pay]
  apply mixed_manna_window_of_bundle_prices 7 v a e (fun t => (p t : ℝ))
  · rw [cv,cv]; exact_mod_cast lo.1
  · rw [cv,cv]; exact_mod_cast lo.2.1
  · rw [cv,cv]; exact_mod_cast lo.2.2
  · have ok : ∀ i j : I, pay p e j ≤ pay p e i ∨
        ∃ t ∈ allocation_bundle e i ∪ allocation_bundle e j,
          (∑ x ∈ (allocation_bundle e j).erase t, p x) ≤
          ∑ x ∈ (allocation_bundle e i).erase t, p x := by decide +kernel
    intro i j
    rcases ok i j with h|⟨t,mem,h⟩
    · left
      unfold value
      unfold pay at h
      dsimp only
      exact_mod_cast h
    refine Or.inr ⟨t,mem,?_⟩
    dsimp only
    exact_mod_cast h
  have buys : ∀ i, ∀ S ∈ (univ : Finset G).powerset, need p e i S := by
    unfold need
    decide +kernel
  intro i S
  obtain ⟨w,s⟩ := buys i S (mem_powerset.mpr (subset_univ _))
  unfold value v
  unfold pay at w s
  constructor
  · exact_mod_cast w
  exact_mod_cast s

theorem premise : MannaCycle.same v ∧ cell v 0 1 a ∧ 0 < v 2 0 ∧ v 2 1 < 0 ∧ pattern v a := by
  refine ⟨?_,?_,by unfold v; exact_mod_cast (show 0 < u 2 0 by decide),by unfold v; exact_mod_cast (show u 2 1 < 0 by decide),?_⟩
  · let b : G → Bool := ![true,false,true,true,false,false,false]
    have h : ∀ i t, if b t then 0 ≤ u i t else u i t ≤ 0 := by decide +kernel
    refine ⟨b,?_⟩
    intro i t
    have l := h i t
    unfold v
    split_ifs at l ⊢ <;> exact_mod_cast l
  · refine ⟨by decide,by decide,by decide,by decide,?_⟩
    have h : ∀ x y t i, u i t ≤ u (a x y t) t := by decide +kernel
    intro x y t i
    unfold v
    exact_mod_cast h x y t i
  refine ⟨?_,Or.inr ?_,Or.inl ?_,Or.inr (Or.inr ⟨?_,?_⟩)⟩
  all_goals
    apply badOf _ (u _) _ _ _ (fun _ => rfl)
    unfold bad
    decide +kernel
end MannaStatic

open MannaStatic MixedManna Finset

theorem mixed_manna_price_window_static_prices :
    MannaCycle.same MannaStatic.v ∧ MannaWindow.cell MannaStatic.v 0 1 a ∧
    0 < MannaStatic.v 2 0 ∧ MannaStatic.v 2 1 < 0 ∧ MannaWindow.pattern MannaStatic.v a ∧
    (∀ i t, MannaStatic.v i t ≠ 0) ∧
    (∀ t, t ≠ 0 → t ≠ 1 → ∀ i, a false false t ≠ i →
      MannaStatic.v i t < MannaStatic.v (a false false t) t) ∧
    MannaWindow.rescue MannaStatic.v a ∧
    (∀ k t, (∀ i, i ≠ k → MannaStatic.v i t ≤ MannaStatic.price k t) ∧
      ∃ i, i ≠ k ∧ MannaStatic.v i t = MannaStatic.price k t) ∧
    ¬ ∃ (k : MannaStatic.I) (B : MannaStatic.Alloc),
      (∀ t, B t ≠ k → MannaStatic.v (B t) t = MannaStatic.price k t) ∧
      value MannaStatic.v (a false false) 0 0 ≤ value MannaStatic.v B 0 0 ∧
      value MannaStatic.v (a true true) 1 1 ≤ value MannaStatic.v B 1 1 ∧
      value MannaStatic.v (a true false) 2 2 ≤ value MannaStatic.v B 2 2 ∧
      fair (fun _ => MannaStatic.price k) B ∧
      (∀ S : Finset MannaStatic.G,
        (value MannaStatic.v B k k ≤ ∑ t ∈ S, MannaStatic.v k t →
          (∑ t ∈ allocation_bundle B k, MannaStatic.price k t) ≤ ∑ t ∈ S, MannaStatic.price k t) ∧
        (value MannaStatic.v B k k < ∑ t ∈ S, MannaStatic.v k t →
          (∑ t ∈ allocation_bundle B k, MannaStatic.price k t) < ∑ t ∈ S, MannaStatic.price k t)) := by
  obtain ⟨s,c,g,b,f⟩ := MannaStatic.premise
  refine ⟨s,c,g,b,f,?_,?_,MannaStatic.signed,?_,?_⟩
  · have h : ∀ i t, MannaStatic.u i t ≠ 0 := by decide +kernel
    intro i t
    unfold MannaStatic.v
    exact_mod_cast h i t
  · have h : ∀ t, t ≠ 0 → t ≠ 1 → ∀ i, a false false t ≠ i →
        MannaStatic.u i t < MannaStatic.u (a false false t) t := by decide +kernel
    intro t hp hq i ne
    unfold MannaStatic.v
    exact_mod_cast h t hp hq i ne
  · have h : ∀ k t, (∀ i, i ≠ k → MannaStatic.u i t ≤ q k t) ∧
        ∃ i, i ≠ k ∧ MannaStatic.u i t = q k t := by decide +kernel
    intro k t
    obtain ⟨bound,i,ne,eq⟩ := h k t
    unfold MannaStatic.v MannaStatic.price
    refine ⟨fun j h => ?_,i,ne,?_⟩
    · exact_mod_cast bound j h
    exact_mod_cast eq
  rintro ⟨k,B,top,h0,h1,h2,fair,demand⟩
  have base : MannaStatic.pay (MannaStatic.u 0) (a false false) 0 = -30 ∧
      MannaStatic.pay (MannaStatic.u 1) (a true true) 1 = -189 ∧
      MannaStatic.pay (MannaStatic.u 2) (a true false) 2 = -291 := by decide +kernel
  have cv (D : MannaStatic.Alloc) (i) :
      value MannaStatic.v D i i = (MannaStatic.pay (MannaStatic.u i) D i : ℝ) := by
    simp [value,MannaStatic.pay,MannaStatic.v]
  rw [cv,cv,base.1] at h0
  rw [cv,cv,base.2.1] at h1
  rw [cv,cv,base.2.2] at h2
  have won (t) : B t = k ∨ MannaStatic.u (B t) t = q k t := by
    by_cases h : B t = k
    · exact Or.inl h
    have eq := top t h
    unfold MannaStatic.v MannaStatic.price at eq
    exact Or.inr (by exact_mod_cast eq)
  have test : ∀ S ∈ cut k, need (q k) B k S := by
    intro S _
    obtain ⟨h,l⟩ := demand S
    unfold value MannaStatic.v MannaStatic.price at h l
    unfold need MannaStatic.pay
    constructor
    · exact_mod_cast h
    exact_mod_cast l
  obtain ⟨i,j,z⟩ := checks k B won (by exact_mod_cast h0) (by exact_mod_cast h1)
    (by exact_mod_cast h2) test
  have fail := badOf (fun _ => MannaStatic.price k) _ _ _ _ (fun _ => rfl) z
  rcases fair i j with ok|⟨t,ht,ok⟩
  · exact fail.1.not_ge ok
  exact (fail.2 t ht).not_ge ok
