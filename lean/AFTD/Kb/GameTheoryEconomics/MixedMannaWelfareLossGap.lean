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
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary

/-!
# mixed_manna_welfare_loss_gap

Topic: fair_division   Node: 57b800d8780f

Provenance: original. Related work: OP-13, arXiv:1807.10684. IN-3215. Experiments 86427, 86431, 86433, 86437, 86440, 86442.

Fix any real n with 4 ≤ n. There exist a profile w : Fin 3 → Fin 5 → ℝ of additive bids and a family A : MannaWindow.Corners 5 of assignments satisfying all the following properties. The full residual hypothesis MannaBuyer.residual w 0 1 A holds (including the four exclusions). The pivot bids are w 2 0 = 2*n + 3 and w 2 1 = -(2*n + 2). At A false false the own utilities of agents 0, 1, 2 are -2, 0, 0 respectively. For any assignment B : Fin 5 → Fin 3 the own utility of i is MixedManna.value w B i i. B meets the floors if and only if these own utilities are respectively at least those of agent 0 in A false false, agent 1 in A true true and agent 2 in A true false. Define loss B as the sum of the three own utilities at A false false minus their sum at B. Use MixedManna.fair w B for EF1 and MixedManna.efficient w B for integral Pareto efficiency. There exist two complete assignments F and E for this same w and A with all the following properties simultaneously. F meets the floors, is EF1 and has loss 2. Every agent weakly prefers its own bundle in A false false to its own in F and at least one agent strictly prefers it. E meets the floors, is EF1 and Pareto efficient and has loss n-1. Finally, for every assignment B that is EF1, either B = F or n-1 ≤ loss B, including B that do not meet the floors.
-/

namespace MannaWelfare
open Finset MannaCycle MannaSplit MixedManna
abbrev I := Fin 3
abbrev G := Fin 5
abbrev Alloc := G → I


def u : Bool → I → G → ℤ
  | false => ![![11,-20,-1,-1,-20],![9,-10,-4,-4,-8],![11,-10,-10,-10,-1]]
  | true => ![![2,-4,0,0,-4],![2,-2,-1,-1,-2],![2,-2,-2,-2,0]]
def f : Alloc := ![1,1,0,0,2]
def e : Alloc := ![2,2,1,0,2]
def a : MannaWindow.Corners 5 := fun r s =>
  ![if r then 0 else 2, if s then 1 else 2, 0, 0, 2]
noncomputable def v (s : ℝ) (i : I) (x : G) : ℝ :=
  (u false i x : ℝ) + s * (u true i x : ℝ)
def z (b : Bool) (i : I) (S : Finset G) : ℤ := ∑ x ∈ S, u b i x
def w (b : Bool) (X : Alloc) (i : I) := z b i (allocation_bundle X i)

theorem cv (s : ℝ) (i : I) (S : Finset G) :
    (∑ x ∈ S, v s i x) = (z false i S : ℝ) + s * (z true i S : ℝ) := by
  simp only [v,z,Int.cast_sum,mul_sum,sum_add_distrib]

theorem cw (s : ℝ) (X : Alloc) (i : I) :
    value (v s) X i i = (w false X i : ℝ) + s * (w true X i : ℝ) := cv _ _ _

def bad (X : Alloc) (i j : I) : Prop :=
  (w false X i < z false i (allocation_bundle X j) ∧
   w true X i ≤ z true i (allocation_bundle X j)) ∧
  ∀ x ∈ allocation_bundle X i ∪ allocation_bundle X j,
    z false i ((allocation_bundle X i).erase x) < z false i ((allocation_bundle X j).erase x) ∧
    z true i ((allocation_bundle X i).erase x) ≤ z true i ((allocation_bundle X j).erase x)

def weaker (X : Alloc) : Prop :=
  (∃ i, w false X i < w false e i ∧ w true X i ≤ w true e i) ∨
  (∀ b i, w b X i ≤ w b e i)



def total (b : Bool) (X : Alloc) := w b X 0 + w b X 1 + w b X 2
def block (X : Alloc) : Prop :=
  weaker X ∧ ((total false X ≤ -5 ∧ total true X ≤ -1) ∨
    (∀ t, X t = f t) ∨ bad X 0 1 ∨ bad X 1 2 ∨ bad X 2 1 ∨ bad X 1 0)

set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 3000
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000


theorem check : ∀ g c i j k : I, block ![g,c,i,j,k] := by
  unfold block weaker bad
  decide +kernel

theorem checked (X : Alloc) : block X := by
  have eq : ![X 0,X 1,X 2,X 3,X 4] = X := by funext i; fin_cases i <;> rfl
  rw [← eq]
  exact check _ _ _ _ _

variable {s : ℝ}
theorem liftLe (hs : 0 ≤ s) {a b c d : ℤ} (h : a ≤ c) (k : b ≤ d) :
    (a : ℝ) + s * b ≤ c + s * d :=
  add_le_add (by exact_mod_cast h) (mul_le_mul_of_nonneg_left (by exact_mod_cast k) hs)

theorem liftLt (hs : 0 ≤ s) {a b c d : ℤ} (h : a < c) (k : b ≤ d) :
    (a : ℝ) + s * b < c + s * d :=
  add_lt_add_of_lt_of_le (by exact_mod_cast h) (mul_le_mul_of_nonneg_left (by exact_mod_cast k) hs)

theorem fail_of (hs : 0 ≤ s) (X : Alloc) (i j : I) (h : bad X i j) : fails (v s) X i j := by
  unfold fails value
  simp only [cv]
  exact ⟨liftLt hs h.1.1 h.1.2, fun x hx => liftLt hs (h.2 x hx).1 (h.2 x hx).2⟩

theorem signs (hs : 0 ≤ s) : same (v s) := by
  let sign : G → Bool := fun x => decide (x = 0)
  refine ⟨sign,?_⟩
  have test : ∀ b i x, if sign x then 0 ≤ u b i x else u b i x ≤ 0 := by
    unfold sign
    decide +kernel
  intro i x
  have ha := test false i x
  have hb := test true i x
  split <;> rename_i h <;> simp only [h,if_true] at ha hb
  · simpa only [v,Int.cast_zero,mul_zero,add_zero] using liftLe hs ha hb
  · simpa only [v,Int.cast_zero,mul_zero,add_zero] using liftLe hs ha hb

theorem square (hs : 0 ≤ s) : MannaWindow.cell (v s) 0 1 a := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  have hb : ∀ d r t x i, u d i x ≤ u d (a r t x) x := by decide +kernel
  exact fun r t x i => liftLe hs (hb false r t x i) (hb true r t x i)


theorem arrows (hs : 0 ≤ s) : MannaWindow.pattern (v s) a := by
  refine ⟨?_, Or.inr ?_, Or.inr ?_, Or.inl ?_⟩ <;>
    apply fail_of hs <;> unfold bad <;> decide +kernel

theorem fair_e (hs : 0 ≤ s) : fair (v s) e := by
  have cert : ∀ i j,
      (∀ b, z b i (allocation_bundle e j) ≤ w b e i) ∨
      ∃ x ∈ allocation_bundle e i ∪ allocation_bundle e j, ∀ b,
      z b i ((allocation_bundle e j).erase x) ≤ z b i ((allocation_bundle e i).erase x) := by
    decide +kernel
  intro i j
  rcases cert i j with h|⟨x,hx,h⟩
  · left
    unfold value
    rw [cv,cv]
    exact liftLe hs (h false) (h true)
  · refine Or.inr ⟨x,hx,?_⟩
    rw [cv,cv]
    exact liftLe hs (h false) (h true)

theorem fair_f (hs : 0 ≤ s) : fair (v s) f := by
  have cert : ∀ i j,
      (∀ b, z b i (allocation_bundle f j) ≤ w b f i) ∨
      ∃ x ∈ allocation_bundle f i ∪ allocation_bundle f j, ∀ b,
      z b i ((allocation_bundle f j).erase x) ≤ z b i ((allocation_bundle f i).erase x) := by
    decide +kernel
  intro i j
  rcases cert i j with h|⟨x,hx,h⟩
  · left
    unfold value
    rw [cv,cv]
    exact liftLe hs (h false) (h true)
  · refine Or.inr ⟨x,hx,?_⟩
    rw [cv,cv]
    exact liftLe hs (h false) (h true)

theorem efficient_e (hs : 0 ≤ s) : efficient (v s) e := by
  rintro ⟨X,h,⟨j,hj⟩⟩

  have hw := (checked X).1
  rcases hw with ⟨i,b,c⟩|t
  · apply (not_lt_of_ge (h i))
    rw [cw,cw]
    exact liftLt hs b c
  · apply (not_le_of_gt hj)
    rw [cw,cw]
    exact liftLe hs (t false j) (t true j)


theorem classify (hs : 0 ≤ s) (X : Alloc) (hf : fair (v s) X) :
    X = f ∨ (∑ i, value (v s) X i i) ≤ -5 - s := by
  have good (i j) : ¬ bad X i j := by
    intro h
    have hh := fail_of hs X i j h
    rcases hf i j with t|⟨x,hx,t⟩
    · exact (not_lt_of_ge t) hh.1
    exact (not_lt_of_ge t) (hh.2 x hx)
  have h := (checked X).2
  simp only [good,or_false] at h
  rcases h with ⟨p,q⟩ | h
  · right
    have bound := liftLe hs p q
    simp only [total,Int.cast_add,Int.cast_neg,Int.cast_ofNat,Int.cast_one] at bound
    rw [Fin.sum_univ_three,cw,cw,cw]
    linarith only [bound]
  exact Or.inl (funext h)

theorem levels (s : ℝ) :
    value (v s) (a false false) 0 0 = -2 ∧
    value (v s) (a false false) 1 1 = 0 ∧
    value (v s) (a false false) 2 2 = 0 ∧
    value (v s) (a true true) 1 1 = -10 - 2*s ∧
    value (v s) (a true false) 2 2 = -11 - 2*s ∧
    value (v s) f 0 0 = -2 ∧ value (v s) f 1 1 = -1 ∧ value (v s) f 2 2 = -1 ∧
    value (v s) e 0 0 = -1 ∧ value (v s) e 1 1 = -4 - s ∧ value (v s) e 2 2 = 0 ∧
    v s 2 0 = 11 + 2*s ∧ v s 2 1 = -10 - 2*s := by
  have c : ∀ b, w b (a false false) 0 = (if b then 0 else -2) ∧
      w b (a false false) 1 = 0 ∧ w b (a false false) 2 = 0 ∧
      w b (a true true) 1 = (if b then -2 else -10) ∧
      w b (a true false) 2 = (if b then -2 else -11) ∧
      w b f 0 = (if b then 0 else -2) ∧ w b f 1 = (if b then 0 else -1) ∧
      w b f 2 = (if b then 0 else -1) ∧ w b e 0 = (if b then 0 else -1) ∧
      w b e 1 = (if b then -1 else -4) ∧ w b e 2 = 0 ∧
      u b 2 0 = (if b then 2 else 11) ∧ u b 2 1 = (if b then -2 else -10) := by decide +kernel
  obtain ⟨d,h,i,j,k,l,m,n,o,p,q,g,t⟩ := c false
  obtain ⟨d',h',i',j',k',l',m',n',o',p',q',g',t'⟩ := c true
  simp only [cw,d,h,i,j,k,l,m,n,o,p,q,d',h',i',j',k',l',m',n',o',p',q',v,g,t,g',t']
  norm_num
  ring_nf
  simp

theorem residual (hs : 0 ≤ s) : MannaBuyer.residual (v s) 0 1 a := by
  obtain ⟨x,y,h,_,_,_,_,_,_,_,_,p,q⟩ := levels s
  refine ⟨signs hs,square hs,by linarith,by linarith,arrows hs,?_,?_,?_,?_⟩
  · rintro ⟨t,_,_,_,gain,b,_⟩
    by_cases ht : t = 0
    · rw [ht] at b
      linarith
    have test : ∀ b t, t ≠ 0 → u b 0 t ≤ 0 := by decide +kernel
    have hn : v s 0 t ≤ 0 := by
      simpa only [v,Int.cast_zero,mul_zero,add_zero] using
        liftLe hs (test false t ht) (test true t ht)
    linarith
  · rintro ⟨t,D,ht,hn,_,_,_,b,⟨_,l,_⟩,_⟩
    have cases : ∀ t, a false false t = 2 → t = 0 ∨ t = 1 ∨ t = 4 := by decide +kernel
    have lt : v s 2 t ≤ 0 → 2 * v s 1 t < v s 2 t := by
      rcases cases t ht with rfl|rfl|rfl
      · linarith
      · have eq : v s 1 1 = v s 2 1 := rfl
        linarith
      · have k : v s 1 4 = (-8:ℤ) + s * (-2:ℤ) := rfl
        have j : v s 2 4 = (-1:ℤ) + s * (0:ℤ) := rfl
        norm_num at k j
        linarith
    linarith [lt hn]
  · intro agg
    let S := ((univ.erase (0:G)).erase 1)
    have t : z false 1 S = -16 ∧ z true 1 S = -4 := by unfold S; decide +kernel
    have b : -(∑ x ∈ S, v s 1 x) ≤ MannaWalk.spread (v s) 0 1 1 := by
      rw [← sum_neg_distrib]
      exact sum_le_sum fun x _ => neg_le_abs _
    rw [cv,t.1,t.2] at b
    have r := agg.2.1
    have eq : v s 1 1 = v s 2 1 := rfl
    norm_num at b
    linarith
  · rintro ⟨H,K,_,ek,_,hk,_⟩
    have hK := hk {0,1} (by decide)
    have hv : value (v s) (a false false) 1 0 = -8 - 2*s := by
      have e1 : z false 1 (allocation_bundle (a false false) 0) = -8 := by decide +kernel
      have e2 : z true 1 (allocation_bundle (a false false) 0) = -2 := by decide +kernel
      rw [value,cv,e1,e2]
      norm_num
      ring
    have k : z false 1 {0,1} = -1 ∧ z true 1 {0,1} = 0 := by decide +kernel
    rw [cv,k.1,k.2] at hK
    norm_num at hK
    rcases ek with hh|⟨L,hl,_,hh⟩ <;> linarith

end MannaWelfare
open MixedManna MannaWelfare

theorem mixed_manna_welfare_loss_gap (n : ℝ) (hn : 4 ≤ n) :
    ∃ (w : Fin 3 → Fin 5 → ℝ) (A : MannaWindow.Corners 5),
      MannaBuyer.residual w 0 1 A ∧
      w 2 0 = 2*n + 3 ∧ w 2 1 = -(2*n + 2) ∧
      MixedManna.value w (A false false) 0 0 = -2 ∧
      MixedManna.value w (A false false) 1 1 = 0 ∧
      MixedManna.value w (A false false) 2 2 = 0 ∧
      let floor := fun B : Fin 5 → Fin 3 =>
        MixedManna.value w (A false false) 0 0 ≤ MixedManna.value w B 0 0 ∧
        MixedManna.value w (A true true) 1 1 ≤ MixedManna.value w B 1 1 ∧
        MixedManna.value w (A true false) 2 2 ≤ MixedManna.value w B 2 2
      let loss := fun B : Fin 5 → Fin 3 =>
        (∑ i, MixedManna.value w (A false false) i i) - ∑ i, MixedManna.value w B i i
      ∃ F E, floor F ∧ MixedManna.fair w F ∧ loss F = 2 ∧
        (∀ i, MixedManna.value w F i i ≤ MixedManna.value w (A false false) i i) ∧
        (∃ i, MixedManna.value w F i i < MixedManna.value w (A false false) i i) ∧
        floor E ∧ MixedManna.fair w E ∧ MixedManna.efficient w E ∧ loss E = n - 1 ∧
        ∀ B, MixedManna.fair w B → B = F ∨ n - 1 ≤ loss B := by
  let s := n - 4
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have sn : n = s + 4 := by dsimp [s]; ring
  obtain ⟨x,y,h,r,t,xF,yF,hF,xE,yE,hE,p,q⟩ := levels s
  refine ⟨v s,a,residual hs,by linarith,by linarith,x,y,h,
    f,e,⟨by linarith,by linarith,by linarith⟩,fair_f hs,?_,?_,
    ⟨1,by linarith⟩,⟨by linarith,by linarith,by linarith⟩,fair_e hs,efficient_e hs,?_,?_⟩
  · simp only [Fin.sum_univ_three]
    linarith
  · intro i
    fin_cases i <;> simp <;> linarith
  · simp only [Fin.sum_univ_three]
    linarith
  intro B hf
  rcases MannaWelfare.classify hs B hf with he|le
  · exact Or.inl he
  right
  rw [Fin.sum_univ_three (fun i => value (v s) (a false false) i i)]
  linarith
