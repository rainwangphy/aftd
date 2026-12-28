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
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary

/-!
# mixed_manna_equal_total_welfare_gap

Topic: fair_division   Node: 60c6a32329f0

Provenance: original. Related work: OP-13, arXiv:1807.10684 (the two-agent result). In arXiv:2609.01580 the large welfare gap is between unrestricted and fair optima and a best fair allocation is fractionally efficient. Here the gap is inside EF1, with fixed size, equal positive row totals and integral efficiency. IN-3241, experiments 87132–87135.

For every real n ≥ 7 there are additive real valuations w for three agents on nine items and a price square A satisfying MannaBuyer.residual w 0 1 A (including its four exclusions), with an EF1 failure by 1 toward 0 at corner 11. No item value is zero and each agent values the full set at 20n−12. Welfare means the sum of the three own utilities. At corner 00 it is 24n−3, and exchanging the bundles of 0 and 1 there while keeping 2's bundle gives welfare 24n−9. The maximum welfare over complete EF1 allocations is 24n−5, attained. The maximum welfare over complete EF1 and Pareto-efficient allocations is 23n−3, attained even with the utility floors for agents 0,1,2 given by their respective own utilities at 00,11,10. Both upper bounds hold without the floors.
-/

namespace MannaDouble
open Finset MannaCycle MannaSplit MixedManna
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxRecDepth 9000
set_option maxHeartbeats 2400000
abbrev I := Fin 3
abbrev G := Fin 9
abbrev Alloc := G → I

def u : Bool → I → G → ℤ
  | false => ![![210,-227,-1,-1,-209,119,119,119,-1],
                ![209,-211,-4,-4,-216,119,119,119,-3],
                ![210,-211,-19,-20,-209,126,126,126,-1]]
  | true => ![![30,-31,0,0,-30,17,17,17,0],
               ![30,-30,0,0,-31,17,17,17,0],
               ![30,-30,-2,-2,-30,18,18,18,0]]
def e : Alloc := ![0,2,0,0,0,0,2,2,2]
def f : Alloc := ![2,2,0,0,2,2,2,2,1]
def a : MannaWindow.Corners 9 := fun r s =>
  ![if r then 0 else 2, if s then 1 else 2, 0, 0, 2, 2, 2, 2, 2]
noncomputable def v (s : ℝ) (i : I) (x : G) : ℝ :=
  (u false i x : ℝ) + s * (u true i x : ℝ)
def z (b : Bool) (i : I) (S : Finset G) : ℤ := ∑ x ∈ S, u b i x
def w (b : Bool) (X : Alloc) (i : I) := z b i (allocation_bundle X i)
def total (b : Bool) (X : Alloc) := w b X 0 + w b X 1 + w b X 2

def bad (X : Alloc) (i j : I) : Prop :=
  (w false X i < z false i (allocation_bundle X j) ∧
   w true X i ≤ z true i (allocation_bundle X j)) ∧
  ∀ t : G,
    w false X i - (if X t = i then u false i t else 0) <
      z false i (allocation_bundle X j) - (if X t = j then u false i t else 0) ∧
    w true X i - (if X t = i then u true i t else 0) ≤
      z true i (allocation_bundle X j) - (if X t = j then u true i t else 0)

def improves (X Y : Alloc) : Prop :=
  (∀ b i, w b X i ≤ w b Y i) ∧ w false X 1 < w false Y 1

def blocked (X : Alloc) : Prop :=
  bad X 0 1 ∨ bad X 1 0 ∨
  ((total false X ≤ 163 ∧ total true X ≤ 24) ∧
   (improves X ![1,1,0,0,2,2,2,2,2] ∨ improves X ![0,2,0,0,0,2,2,2,1] ∨
    improves X ![1,1,0,1,2,2,2,2,2]))

def below (X : Alloc) : Prop :=
   ∃ i, w false X i < w false e i ∧ w true X i ≤ w true e i

def small (g c d : I) (r t : Bool) (l : I) : Alloc :=
  ![g,c,if r then 1 else 0,if t then 1 else 0,d,2,2,2,l]

def ok (x : G) (i : I) : Bool := decide (u false (a false false x) x < u false i x + 7)

theorem check010 : ∀ p q l, let X := small 0 1 0 p q l
    below X ∧ bad X 1 2 := by
  unfold below  bad
  decide +kernel

theorem check012 : ∀ p q l, let X := small 0 1 2 p q l
    below X ∧ bad X 1 2 := by
  unfold below  bad
  decide +kernel

theorem check020 : ∀ p q l, let X := small 0 2 0 p q l
    below X ∧ bad X 1 2 := by
  unfold below  bad
  decide +kernel

theorem check022 : ∀ p q l, let X := small 0 2 2 p q l
    below X ∧ bad X 2 0 := by
  unfold below  bad
  decide +kernel

theorem check110 : ∀ p q l, let X := small 1 1 0 p q l
    below X ∧ bad X 0 2 := by
  unfold below  bad
  decide +kernel

theorem check112 : ∀ p q l, let X := small 1 1 2 p q l
    below X ∧ bad X 0 2 := by
  unfold below  bad
  decide +kernel

theorem check120 : ∀ p q l, let X := small 1 2 0 p q l
    below X ∧ bad X 0 2 := by
  unfold below  bad
  decide +kernel

theorem check122 : ∀ p q l, let X := small 1 2 2 p q l
    below X ∧ bad X 2 1 := by
  unfold below  bad
  decide +kernel

theorem check210 : ∀ p q l, let X := small 2 1 0 p q l
    below X ∧ bad X 0 2 := by
  unfold below  bad
  decide +kernel

theorem check212 : ∀ p q l, let X := small 2 1 2 p q l
    below X ∧ bad X 0 2 := by
  unfold below  bad
  decide +kernel

theorem check220 : ∀ p q l, let X := small 2 2 0 p q l
    below X ∧ bad X 0 2 := by
  unfold below  bad
  decide +kernel

theorem check222 : ∀ p q l, let X := small 2 2 2 p q l
    below X ∧ blocked X := by
  unfold below blocked improves bad
  decide +kernel
theorem cv (s : ℝ) (i : I) (S : Finset G) :
    (∑ x ∈ S, v s i x) = (z false i S : ℝ) + s * (z true i S : ℝ) := by
  simp only [v,z,Int.cast_sum,mul_sum,sum_add_distrib]

theorem cw (s : ℝ) (X : Alloc) (i : I) :
    value (v s) X i i = (w false X i : ℝ) + s * (w true X i : ℝ) := cv _ _ _

variable {s : ℝ}
theorem liftLe (hs : 0 ≤ s) {a b c d : ℤ} (h : a ≤ c) (k : b ≤ d) :
    (a : ℝ) + s * b ≤ c + s * d :=
  add_le_add (by exact_mod_cast h) (mul_le_mul_of_nonneg_left (by exact_mod_cast k) hs)

theorem liftLt (hs : 0 ≤ s) {a b c d : ℤ} (h : a < c) (k : b ≤ d) :
    (a : ℝ) + s * b < c + s * d :=
  add_lt_add_of_lt_of_le (by exact_mod_cast h) (mul_le_mul_of_nonneg_left (by exact_mod_cast k) hs)


theorem fail_of (hs : 0 ≤ s) (X : Alloc) (i j : I) (h : bad X i j) : fails (v s) X i j := by
  constructor
  · unfold value
    rw [cv,cv]
    exact liftLt hs h.1.1 h.1.2
  intro t _
  rw [erase_value,erase_value]
  have k := liftLt hs (h.2 t).1 (h.2 t).2
  simp only [Int.cast_sub,Int.cast_ite,Int.cast_zero,w] at k
  simp only [value,cv]
  simp only [v]
  split_ifs at k ⊢ <;> linarith only [k]

theorem signs (hs : 0 ≤ s) : same (v s) := by
  let sign : G → Bool := fun x => decide (x = 0 ∨ x = 5 ∨ x = 6 ∨ x = 7)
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
  refine ⟨?_, Or.inr ?_, Or.inl ?_, Or.inl ?_⟩ <;>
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


theorem row_sum (s : ℝ) (i : I) : ∑ t, v s i t = 128 + 20*s := by
  have h : ∀ i, z false i univ = 128 ∧ z true i univ = 20 := by decide +kernel
  rw [cv,(h i).1,(h i).2]
  norm_num
  ring

theorem strict (hs : 0 ≤ s) (i : I) (t : G) : v s i t ≠ 0 := by
  have h : ∀ i t, (u false i t < 0 ∧ u true i t ≤ 0) ∨ (0 < u false i t ∧ 0 ≤ u true i t) := by
    decide +kernel
  rcases h i t with h|h
  · apply ne_of_lt
    simpa [v] using liftLt hs h.1 h.2
  apply ne_of_gt
  simpa [v] using liftLt hs h.1 h.2

theorem levels (s : ℝ) :
    value (v s) (a false false) 0 0 = -2 ∧
    value (v s) (a false false) 1 1 = 0 ∧
    value (v s) (a false false) 2 2 = 167 + (24)*s ∧
    value (v s) (a true true) 1 1 = -211 + (-30)*s ∧
    value (v s) (a true false) 2 2 = -43 + (-6)*s ∧
    value (v s) (a false false) 0 1 = 0 ∧
    value (v s) (a false false) 1 0 = -8 ∧
    value (v s) e 0 0 = 118 + (17)*s ∧
    value (v s) e 1 1 = 0 ∧
    value (v s) e 2 2 = 40 + (6)*s ∧
    value (v s) f 0 0 = -2 ∧
    value (v s) f 1 1 = -3 ∧
    value (v s) f 2 2 = 168 + (24)*s ∧
    v s 2 0 = 210 + (30)*s ∧
    v s 2 1 = -211 + (-30)*s := by
  have ueq : ∀ b, z b 0 (allocation_bundle (a false false) 0) = (if b then 0 else -2) ∧
      z b 1 (allocation_bundle (a false false) 1) = (if b then 0 else 0) ∧
      z b 2 (allocation_bundle (a false false) 2) = (if b then 24 else 167) ∧
      z b 1 (allocation_bundle (a true true) 1) = (if b then -30 else -211) ∧
      z b 2 (allocation_bundle (a true false) 2) = (if b then -6 else -43) ∧
      z b 0 (allocation_bundle (a false false) 1) = (if b then 0 else 0) ∧
      z b 1 (allocation_bundle (a false false) 0) = (if b then 0 else -8) ∧
      z b 0 (allocation_bundle e 0) = (if b then 17 else 118) ∧
      z b 1 (allocation_bundle e 1) = (if b then 0 else 0) ∧
      z b 2 (allocation_bundle e 2) = (if b then 6 else 40) ∧
      z b 0 (allocation_bundle f 0) = (if b then 0 else -2) ∧
      z b 1 (allocation_bundle f 1) = (if b then 0 else -3) ∧
      z b 2 (allocation_bundle f 2) = (if b then 24 else 168) ∧
      u b 2 0 = (if b then 30 else 210) ∧
      u b 2 1 = (if b then -30 else -211) := by decide +kernel
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14⟩ := ueq false
  obtain ⟨q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14⟩ := ueq true
  simp only [value,cv]
  simp only [v,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14,q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14]
  norm_num
  ring_nf
  simp


theorem residual (hs : 0 ≤ s) : MannaBuyer.residual (v s) 0 1 a := by
  obtain ⟨x,y,h,_,_,_,hv,_,_,_,_,_,_,p,q⟩ := levels s
  refine ⟨signs hs,square hs,by linarith only [hs,p],by linarith only [hs,q],arrows hs,?_,?_,?_,?_⟩
  · rintro ⟨t,_,_,_,_,_,_,tail⟩
    obtain ⟨j,hj⟩ := tail 2
    have Z : ∀ t j : G, ∃ k ∈ ((univ.erase (0:G)).erase t).erase j,
        u false 2 k = 126 ∧ u true 2 k = 18 := by decide +kernel
    obtain ⟨k,hk,ha,hb⟩ := Z t j
    have pos : 0 < v s 2 k := by
      rw [v,ha,hb]
      norm_num
      linarith
    have sing := single_le_sum (f := fun x => max 0 (v s 2 x)) (fun _ _ => le_max_left _ _) hk
    exact (pos.trans_le ((le_max_right _ _).trans (sing.trans (hj.trans_eq y)))).false
  · rintro ⟨t,D,ht,_,_,_,_,b,⟨l,_,_⟩,_⟩
    have hh := (square hs).2.2.2.2 false false t 1
    rw [ht] at hh
    rw [h] at b
    rw [x] at l
    linarith only [hs,b,l,hh]
  · intro agg
    have mem : (4:G) ∈ (univ.erase (0:G)).erase 1 := by decide
    have b : -(v s 1 4) ≤ MannaWalk.spread (v s) 0 1 1 :=
      (neg_le_abs _).trans (single_le_sum (f := fun t => |v s 1 t|) (fun _ _ => abs_nonneg _) mem)
    have t : u false 1 4 = -216 ∧ u true 1 4 = -31 ∧ u false 1 1 = -211 ∧ u true 1 1 = -30 := by
      decide +kernel
    have k := b.trans_lt agg.2.1
    simp only [v,t.1,t.2.1,t.2.2.1,t.2.2.2] at k
    norm_num at k
    linarith only [hs,k]
  · rintro ⟨H,K,_,ek,_,hk,_⟩
    have hK := hk {0,1,5} (by decide)
    have k : z false 1 {0,1,5} = 117 ∧ z true 1 {0,1,5} = 17 := by decide +kernel
    rw [cv,k.1,k.2] at hK
    norm_num at hK
    rcases ek with hh|⟨L,hl,_,hh⟩
    · rw [hv] at hh
      linarith only [hs,hK,hh]
    rw [hv,y] at hh
    linarith only [hs,hK,hh,hl]

theorem bills (s : ℝ) (X : Alloc) :
    (∑ i, value (v s) X i i) = ∑ t, v s (X t) t := by
  simp only [value,allocation_bundle,sum_filter]
  rw [sum_comm]
  simp


theorem checked (hs : 0 ≤ s) (X : Alloc) (high : 158+23*s < ∑ i, value (v s) X i i) :
    below X ∧ ((∀ i j, ¬ bad X i j) → blocked X) := by
  have allok (x : G) : ok x (X x) = true := by
    by_contra hn
    have cert : ∀ t i, ok t i ≠ true →
        u false i t + 7 ≤ u false (a false false t) t ∧
        u true i t + 1 ≤ u true (a false false t) t := by decide +kernel
    have k := liftLe hs (cert x (X x) hn).1 (cert x (X x) hn).2
    simp only [Int.cast_add,Int.cast_ofNat,Int.cast_one] at k
    have aux : v s (X x) x + 7 + 1*s ≤ v s (a false false x) x := by
      unfold v
      linarith only [k]
    have count : v s (a false false x) x - v s (X x) x ≤
        ∑ t, (v s (a false false t) t - v s (X t) t) :=
      single_le_sum (fun t _ => sub_nonneg.mpr ((square hs).2.2.2.2 false false t (X t))) (mem_univ _)
    rw [sum_sub_distrib,← bills,← bills,Fin.sum_univ_three (fun i => value (v s) (a false false) i i)] at count
    obtain ⟨a0,a1,a2,_⟩ := levels s
    linarith only [count,a0,a1,a2,aux,high]

  have g : X 0 = 0 ∨ X 0 = 1 ∨ X 0 = 2 := (show ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 by decide) _
  have c : X 1 = 1 ∨ X 1 = 2 :=
    (show ∀ i, ok 1 i = true → i = 1 ∨ i = 2 by decide +kernel) _ (allok 1)
  have d : X 4 = 0 ∨ X 4 = 2 :=
    (show ∀ i, ok 4 i = true → i = 0 ∨ i = 2 by decide +kernel) _ (allok 4)
  have xy : ∀ k, k = 2 ∨ k = 3 → ∀ i, ok k i = true → ∃ b : Bool, (if b then 1 else 0 : I) = i := by
    decide +kernel
  obtain ⟨r,hr⟩ := xy 2 (Or.inl rfl) _ (allok 2)
  obtain ⟨t,ht⟩ := xy 3 (Or.inr rfl) _ (allok 3)
  have zs : ∀ k, k = 5 ∨ k = 6 ∨ k = 7 → ∀ i, ok k i = true → 2 = i := by decide +kernel
  have eq : small (X 0) (X 1) (X 4) r t (X 8) = X := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact hr
    · exact ht
    · rfl
    · exact zs 5 (by decide) _ (allok 5)
    · exact zs 6 (by decide) _ (allok 6)
    · exact zs 7 (by decide) _ (allok 7)
    · rfl
  rw [← eq]
  rcases g with hg|hg|hg <;> rcases c with hc|hc <;> rcases d with hd|hd <;> rw [hg,hc,hd]
  · obtain ⟨l,b⟩ := check010 r t (X 8)
    exact ⟨l,fun h => (h _ _ b).elim⟩
  · obtain ⟨l,b⟩ := check012 r t (X 8)
    exact ⟨l,fun h => (h _ _ b).elim⟩
  · obtain ⟨l,b⟩ := check020 r t (X 8)
    exact ⟨l,fun h => (h _ _ b).elim⟩
  · obtain ⟨l,b⟩ := check022 r t (X 8)
    exact ⟨l,fun h => (h _ _ b).elim⟩
  · obtain ⟨l,b⟩ := check110 r t (X 8)
    exact ⟨l,fun h => (h _ _ b).elim⟩
  · obtain ⟨l,b⟩ := check112 r t (X 8)
    exact ⟨l,fun h => (h _ _ b).elim⟩
  · obtain ⟨l,b⟩ := check120 r t (X 8)
    exact ⟨l,fun h => (h _ _ b).elim⟩
  · obtain ⟨l,b⟩ := check122 r t (X 8)
    exact ⟨l,fun h => (h _ _ b).elim⟩
  · obtain ⟨l,b⟩ := check210 r t (X 8)
    exact ⟨l,fun h => (h _ _ b).elim⟩
  · obtain ⟨l,b⟩ := check212 r t (X 8)
    exact ⟨l,fun h => (h _ _ b).elim⟩
  · obtain ⟨l,b⟩ := check220 r t (X 8)
    exact ⟨l,fun h => (h _ _ b).elim⟩
  · obtain ⟨l,b⟩ := check222 r t (X 8)
    exact ⟨l,fun _ => b⟩

theorem efficient_e (hs : 0 ≤ s) : efficient (v s) e := by
  rintro ⟨X,h,⟨j,hj⟩⟩
  have t : (∑ i, value (v s) e i i) < ∑ i, value (v s) X i i :=
    sum_lt_sum (fun i _ => h i) ⟨j,mem_univ _,hj⟩
  obtain ⟨_,_,_,_,_,_,_,e0,e1,e2,_⟩ := levels s
  have he : (∑ i, value (v s) e i i) = 158+23*s := by
    rw [Fin.sum_univ_three]
    linarith only [e0,e1,e2]
  rw [he] at t
  obtain ⟨i,b,c⟩ := (checked hs X t).1
  apply (not_lt_of_ge (h i))
  rw [cw,cw]
  exact liftLt hs b c

theorem best (hs : 0 ≤ s) (X : Alloc) (hf : fair (v s) X) :
    (∑ i, value (v s) X i i) ≤ 163+24*s ∧
    (efficient (v s) X → (∑ i, value (v s) X i i) ≤ 158+23*s) := by
  by_cases high : 158+23*s < ∑ i, value (v s) X i i
  · have good (i j) : ¬ bad X i j := by
      intro h
      have hh := fail_of hs X i j h
      rcases hf i j with t|⟨x,hx,t⟩
      · exact (not_lt_of_ge t) hh.1
      exact (not_lt_of_ge t) (hh.2 x hx)
    have h := (checked hs X high).2 good
    rcases h with b|b|⟨⟨b,c⟩,im⟩
    · exact (good _ _ b).elim
    · exact (good _ _ b).elim
    constructor
    · have bound := liftLe hs b c
      simp only [total,Int.cast_add,Int.cast_ofNat] at bound
      rw [Fin.sum_univ_three,cw,cw,cw]
      linarith only [bound]
    intro hp
    have no (Y : Alloc) : ¬ improves X Y := by
      rintro ⟨k,p⟩
      apply hp
      refine ⟨Y,?_,1,?_⟩
      · intro j
        rw [cw,cw]
        exact liftLe hs (k false j) (k true j)
      rw [cw,cw]
      exact liftLt hs p (k true 1)
    rcases im with a|a|a <;> exact (no _ a).elim
  exact ⟨by linarith only [high,hs],fun _ => le_of_not_gt high⟩

end MannaDouble
open MannaDouble

theorem mixed_manna_equal_total_welfare_gap (n : ℝ) (hn : 7 ≤ n) :
    ∃ (w : Fin 3 → Fin 9 → ℝ) (A : MannaWindow.Corners 9),
      MannaBuyer.residual w 0 1 A ∧ MannaSplit.fails w (A true true) 1 0 ∧
      (∀ i t, w i t ≠ 0) ∧ (∀ i, (∑ t, w i t) = 20*n - 12) ∧
      (∑ i, MixedManna.value w (A false false) i i) = 24*n - 3 ∧
      MixedManna.value w (A false false) 0 1 + MixedManna.value w (A false false) 1 0 +
        MixedManna.value w (A false false) 2 2 = 24*n - 9 ∧
      (∃ F, MixedManna.fair w F ∧ (∑ i, MixedManna.value w F i i) = 24*n - 5) ∧
      (∃ E, MixedManna.fair w E ∧ MixedManna.efficient w E ∧
        MixedManna.value w (A false false) 0 0 ≤ MixedManna.value w E 0 0 ∧
        MixedManna.value w (A true true) 1 1 ≤ MixedManna.value w E 1 1 ∧
        MixedManna.value w (A true false) 2 2 ≤ MixedManna.value w E 2 2 ∧
        (∑ i, MixedManna.value w E i i) = 23*n - 3) ∧
      ∀ B, MixedManna.fair w B →
        (∑ i, MixedManna.value w B i i) ≤ 24*n - 5 ∧
        (MixedManna.efficient w B → (∑ i, MixedManna.value w B i i) ≤ 23*n - 3) := by
  let s := n - 7
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have sn : n = s + 7 := by dsimp [s]; ring
  obtain ⟨x,y,h,r,t,b,c,xE,yE,hE,xF,yF,hF,_,_⟩ := levels s
  refine ⟨v s,a,residual hs,fail_of hs _ _ _ (by unfold bad; decide +kernel),strict hs,?_,?_,?_,
    ⟨f,fair_f hs,?_⟩,⟨e,fair_e hs,efficient_e hs,?_,?_,?_,?_⟩,?_⟩
  · intro i
    rw [row_sum]
    linarith only [sn]
  · rw [Fin.sum_univ_three]
    linarith only [x,y,h,sn]
  · linarith only [b,c,h,sn]
  · rw [Fin.sum_univ_three]
    linarith only [xF,yF,hF,sn]
  · linarith only [x,xE,hs]
  · linarith only [r,yE,hs]
  · linarith only [t,hE,hs]
  · rw [Fin.sum_univ_three]
    linarith only [xE,yE,hE,sn]
  intro B hf
  obtain ⟨top,po⟩ := best hs B hf
  exact ⟨by linarith only [sn,top],fun hp => by linarith only [sn,po hp]⟩
