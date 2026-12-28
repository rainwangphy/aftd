import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowOfSelectingBuyer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowStaticPrices
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowOfRemaining
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallResidual
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallItems
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary

/-!
# mixed_manna_buyer_zero_required

Topic: fair_division   Node: 3e907f63e6aa

Provenance: helper lemma. OP-13, IN-3183. Three-agent mixed manna price-window route. Compare arXiv:1807.10684. Experiments 86067, 86078, 86084, 86087, 86090.

There is a seven-item square in the residual class of mixed_manna_price_window_remaining with bids (237,210,237) on the moving good and (−210,−204,−204) on the moving chore where exactly buyer 0 works. Here the prices are the maximum of the two nonbuyer bids and every nonbuyer must win its items at that maximum. The allocation must meet the three floors and actual EF1, with all weakly better bundles costing at least as much and strictly better ones strictly more. If the two moving items are together, one may increase the price of the good and decrease that of the chore by the same nonnegative amount before checking bundle demand.
-/

set_option maxRecDepth 12000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 3600

namespace MannaChoose
open Finset MixedManna MannaWindow MannaBuyer
open MannaStatic (bad badOf)
abbrev I := Fin 3
abbrev G := Fin 7
abbrev Alloc := G → I
abbrev U := I → G → ℤ
noncomputable def liftU (u : U) (i : I) (t : G) : ℝ := u i t
def pivots (v : MannaCases.V 7) : Prop :=
  (∀ i, v i 0 = ![(237:ℝ),210,237] i) ∧ (∀ i, v i 1 = ![(-210:ℝ),-204,-204] i)

def premise (u : U) (a : Corners 7) (b : G → Bool) :=
  (∀ i t, if b t then 0 ≤ u i t else u i t ≤ 0) ∧
  (∀ x y, a x y 0 = (if x then 0 else 2)) ∧
  (∀ x y, a x y 1 = (if y then 1 else 2)) ∧
  (∀ x y t, t ≠ 0 → t ≠ 1 → a x y t = a false false t) ∧
  (∀ x y t i, u i t ≤ u (a x y t) t) ∧ 0 < u 2 0 ∧ u 2 1 < 0 ∧
  bad (u 0) (a false false) 0 1 ∧ bad (u 1) (a false true) 1 2 ∧
  bad (u 2) (a true false) 2 0 ∧
  (bad (u 1) (a true true) 1 0 ∨ bad (u 2) (a true true) 2 0)

def outside (u : U) (a : Corners 7) :=
  let D := a false false
  let x := MannaStatic.pay (u 0) D 0
  let y := MannaStatic.pay (u 1) D 1
  let h := MannaStatic.pay (u 2) D 2
  (∀ d, D d = 2 → y ≤ x + u 0 d → y ≤ h - u 2 d → False) ∧
  (∀ d, D d = 2 → u 2 d ≤ 0 → u 2 1 ≤ u 1 d →
    y + u 1 d < h - u 1 d + u 2 d) ∧
  -u 1 1 ≤ (∑ t ∈ (univ.erase (0:G)).erase 1, |u 1 t|) ∧
  x < u 0 0 + u 0 1 ∧ x + MannaStatic.pay (u 0) D 1 < 2*(u 0 0 + u 0 1)

theorem cv (u : U) (B : Alloc) (i j : I) :
    value (liftU u) B i j = (MannaStatic.pay (u i) B j : ℝ) := by simp [value,MannaStatic.pay,liftU]

theorem qualifies (u : U) (a : Corners 7) (b : G → Bool)
    (hp : premise u a b) (ho : outside u a) : residual (liftU u) 0 1 a := by
  obtain ⟨sg,gg,cc,fixed,top,pg,qc,p01,p12,p20,p11⟩ := hp
  obtain ⟨gd,ch,ag,th,th'⟩ := ho
  refine ⟨⟨b,?_⟩,⟨by decide,gg,cc,fixed,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i t
    have z := sg i t
    unfold liftU
    split_ifs at z ⊢ <;> exact_mod_cast z
  · intro x y t i
    unfold liftU
    exact_mod_cast top x y t i
  · unfold liftU
    exact_mod_cast pg
  · unfold liftU
    exact_mod_cast qc
  · have f (B : Alloc) (i j : I) := badOf (liftU u) (u i) B i j (fun _ => rfl)
    refine ⟨f _ _ _ p01,Or.inr (f _ _ _ p12),Or.inl (f _ _ _ p20),?_⟩
    rcases p11 with r|s
    · exact Or.inl (f _ _ _ r)
    exact Or.inr (Or.inr ⟨f _ _ _ s,f _ _ _ p12⟩)
  · rintro ⟨d,hd,_,_,h,l,_⟩
    rw [cv,cv] at h l
    unfold liftU at h l
    exact gd d hd (by exact_mod_cast h) (by exact_mod_cast l)
  · rintro ⟨d,D,hd,nonpos,bound,_,_,low,⟨_,high,_⟩,_⟩
    have l : value (liftU u) (a false false) 2 2 - liftU u 1 d + liftU u 2 d ≤
        value (liftU u) (a false false) 1 1 + liftU u 1 d :=
      (add_le_add low le_rfl).trans high
    rw [cv,cv] at l
    unfold liftU at nonpos bound l
    exact (ch d hd (by exact_mod_cast nonpos) (by exact_mod_cast bound)).not_ge
      (by exact_mod_cast l)
  · intro h
    have l := h.2.1
    unfold MannaWalk.spread liftU at l
    exact ag.not_gt (by exact_mod_cast l)
  · rintro ⟨H,K,e,_,bound,_⟩
    have l := bound {0,1} (by decide)
    rw [sum_insert (by decide : (0:G) ∉ ({1} : Finset G)),sum_singleton] at l
    rcases e with h|⟨L,hL,_,h⟩
    · rw [cv] at h
      have t := l.trans h
      unfold liftU at t
      exact th.not_ge (by exact_mod_cast t)
    rw [cv,cv] at h
    have t : 2 * (liftU u 0 0 + liftU u 0 1) ≤
        (MannaStatic.pay (u 0) (a false false) 0 : ℝ) + MannaStatic.pay (u 0) (a false false) 1 := by
      linarith only [hL,l,h]
    unfold liftU at t
    exact th'.not_ge (by exact_mod_cast t)

def maxima (u q : U) (k : I) :=
  ∀ t, (∀ i, i ≠ k → u i t ≤ q k t) ∧ ∃ i, i ≠ k ∧ u i t = q k t

def need (u q : U) (k : I) (B : Alloc) (i : I) (S : Finset G) :=
  (MannaStatic.pay (u i) B i ≤ ∑ t ∈ S, u i t → MannaStatic.pay (q k) B i ≤ ∑ t ∈ S, q k t) ∧
  (MannaStatic.pay (u i) B i < ∑ t ∈ S, u i t → MannaStatic.pay (q k) B i < ∑ t ∈ S, q k t)

def win (u q : U) (a : Corners 7) (k : I) (B : Alloc) :=
  (∀ t, B t ≠ k → u (B t) t = q k t) ∧
  MannaStatic.pay (u 0) (a false false) 0 ≤ MannaStatic.pay (u 0) B 0 ∧
  MannaStatic.pay (u 1) (a true true) 1 ≤ MannaStatic.pay (u 1) B 1 ∧
  MannaStatic.pay (u 2) (a true false) 2 ≤ MannaStatic.pay (u 2) B 2 ∧
  (∀ i j, MannaStatic.pay (u i) B j ≤ MannaStatic.pay (u i) B i ∨
    ∃ t ∈ allocation_bundle B i ∪ allocation_bundle B j,
      (∑ x ∈ (allocation_bundle B j).erase t, u i x) ≤
      ∑ x ∈ (allocation_bundle B i).erase t, u i x) ∧
  ∀ i, ∀ S ∈ (univ : Finset G).powerset, need u q k B i S

theorem yes (u q : U) (a : Corners 7) (k : I) (B : Alloc)
    (hm : maxima u q k) (ok : win u q a k B) : works (liftU u) 0 1 a k := by
  obtain ⟨own,h0,h1,h2,hf,buy⟩ := ok
  refine ⟨B,fun t => q k t,0,?_,?_,le_rfl,fun _ => rfl,?_,?_,?_,?_,?_⟩
  · intro t
    obtain ⟨l,i,ne,eq⟩ := hm t
    refine ⟨fun j h => ?_,i,ne,?_⟩
    · change (u j t : ℝ) ≤ (q k t : ℝ)
      exact_mod_cast l j h
    change (u i t : ℝ) = (q k t : ℝ)
    exact_mod_cast eq
  · intro t h
    change (u (B t) t : ℝ) = (q k t : ℝ)
    exact_mod_cast own t h
  · rw [cv,cv]; exact_mod_cast h0
  · rw [cv,cv]; exact_mod_cast h1
  · rw [cv,cv]; exact_mod_cast h2
  · intro i j
    rcases hf i j with h|⟨t,mem,h⟩
    · left
      rw [cv,cv]
      exact_mod_cast h
    refine Or.inr ⟨t,mem,?_⟩
    unfold liftU
    exact_mod_cast h
  intro i S
  obtain ⟨w,s⟩ := buy i S (mem_powerset.mpr (subset_univ _))
  simp only [quote,ite_self,add_zero,sub_zero,value,liftU]
  unfold MannaStatic.pay at w s
  constructor
  · exact_mod_cast w
  exact_mod_cast s

def blocked (u q : U) (a : Corners 7) (k : I) (cuts : List (Finset G)) (B : Alloc) :=
  (∀ t, B t = k ∨ u (B t) t = q k t) →
  MannaStatic.pay (u 0) (a false false) 0 ≤ MannaStatic.pay (u 0) B 0 →
  MannaStatic.pay (u 1) (a true true) 1 ≤ MannaStatic.pay (u 1) B 1 →
  MannaStatic.pay (u 2) (a true false) 2 ≤ MannaStatic.pay (u 2) B 2 →
  (∀ S ∈ cuts, (B 0 ≠ B 1 ∨ 0 ∉ S ∨ 1 ∈ S) → need u q k B k S) →
  ∃ i j, bad (u i) B i j

theorem price_sum (q : G → ℝ) (R : ℝ) (S : Finset G) :
    (∑ t ∈ S, quote q 0 1 R t) =
      (∑ t ∈ S, q t) + (if (0:G) ∈ S then R else 0) - (if (1:G) ∈ S then R else 0) := by
  simp [quote,sum_sub_distrib,sum_add_distrib]

theorem no (u q : U) (a : Corners 7) (k : I) (cuts : List (Finset G))
    (hm : maxima u q k) (hf : ∀ r s t z d f g : I, blocked u q a k cuts ![r,s,t,z,d,f,g]) :
    ¬ works (liftU u) 0 1 a k := by
  rintro ⟨B,p,R,maxp,own,nonneg,sep,h0,h1,h2,fair,demand⟩
  have eqp : p = fun t => (q k t : ℝ) := by
    funext t
    obtain ⟨l,i,ne,e⟩ := hm t
    obtain ⟨h,j,n,d⟩ := maxp t
    apply le_antisymm
    · rw [← d]
      unfold liftU
      exact_mod_cast l j n
    rw [← e]
    exact h i ne
  subst p
  have top (t) : B t = k ∨ u (B t) t = q k t := by
    by_cases eq : B t = k
    · exact Or.inl eq
    have h := own t eq
    change (u (B t) t : ℝ) = (q k t : ℝ) at h
    exact Or.inr (by exact_mod_cast h)
  have test : ∀ S ∈ cuts, (B 0 ≠ B 1 ∨ 0 ∉ S ∨ 1 ∈ S) → need u q k B k S := by
    intro S _ hc
    obtain ⟨w,s⟩ := demand k S
    have point : (∑ t ∈ allocation_bundle B k, quote (fun x => (q k x : ℝ)) 0 1 R t) =
        ∑ t ∈ allocation_bundle B k, (q k t : ℝ) := by
      rw [price_sum]
      by_cases e : B 0 = B 1
      · simp [allocation_bundle,e]
      simp [sep e]
    have less : (∑ t ∈ S, quote (fun x => (q k x : ℝ)) 0 1 R t) ≤ ∑ t ∈ S, (q k t : ℝ) := by
      rw [price_sum]
      rcases hc with ne|l|r
      · simp [sep ne]
      · rw [if_neg l,add_zero]
        split <;> linarith only [nonneg]
      rw [if_pos r]
      split <;> linarith only [nonneg]
    rw [point] at w s
    have W := fun h => (w h).trans less
    have L := fun h => (s h).trans_le less
    unfold value liftU at W L
    unfold need MannaStatic.pay
    constructor
    · exact_mod_cast W
    exact_mod_cast L
  have all : blocked u q a k cuts B := by
    have h : B = ![B 0,B 1,B 2,B 3,B 4,B 5,B 6] := by funext i; fin_cases i <;> rfl
    rw [h]
    exact hf _ _ _ _ _ _ _
  rw [cv,cv] at h0 h1 h2
  obtain ⟨i,j,z⟩ := all top (by exact_mod_cast h0) (by exact_mod_cast h1)
    (by exact_mod_cast h2) test
  have fail := badOf (liftU u) (u i) _ _ _ (fun _ => rfl) z
  rcases fair i j with ok|⟨t,ht,ok⟩
  · exact fail.1.not_ge ok
  exact (fail.2 t ht).not_ge ok

end MannaChoose

namespace MannaChoice0
open MannaChoose MannaBuyer MannaWindow
open MannaStatic (bad)
def u : U := ![![237,-210,5,-17,-22,-915,-18],![210,-204,9,-17,-468,-204,-220],![237,-204,9,-33,-85,-204,-35]]
def q : U := ![![237,-204,9,-17,-85,-204,-35],![237,-204,9,-17,-22,-204,-18],![237,-204,9,-17,-22,-204,-18]]
def a : Corners 7 := fun r s => ![if r then 0 else 2,if s then 1 else 2,2,1,0,2,0]
def b : G → Bool := ![true,false,true,false,false,false,false]
def e : Alloc := ![2,2,0,1,0,2,0]
theorem hp : pivots (liftU u) := by
  constructor <;> intro i <;> fin_cases i <;> norm_num [liftU,u,Matrix.cons_val_succ]
theorem hr : residual (liftU u) 0 1 a := by
  apply qualifies u a b
  · unfold premise bad
    decide +kernel
  unfold outside
  decide +kernel
theorem hm : ∀ k, maxima u q k := by
  unfold maxima
  decide +kernel
theorem ok : works (liftU u) 0 1 a 0 := by
  apply yes u q a 0 e (hm _)
  unfold win need
  decide +kernel
theorem fail1 : ¬ works (liftU u) 0 1 a 1 := by
  apply no u q a 1 [∅,{1}] (hm _)
  unfold blocked need bad
  decide +kernel
theorem fail2 : ¬ works (liftU u) 0 1 a 2 := by
  apply no u q a 2 [∅,{3},{2},{1,2},{3,4}] (hm _)
  unfold blocked need bad
  decide +kernel
end MannaChoice0

theorem mixed_manna_buyer_zero_required :
    ∃ (v : MannaCases.V 7) (A : MannaWindow.Corners 7),
      MannaBuyer.residual v 0 1 A ∧ MannaChoose.pivots v ∧
      ∀ k, MannaBuyer.works v 0 1 A k ↔ k = 0 := by
  refine ⟨_,_,MannaChoice0.hr,MannaChoice0.hp,?_⟩
  intro k
  constructor
  · intro h
    fin_cases k
    · rfl
    · exact (MannaChoice0.fail1 h).elim
    · exact (MannaChoice0.fail2 h).elim
  rintro rfl
  exact MannaChoice0.ok
