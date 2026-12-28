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
import AFTD.Kb.GameTheoryEconomics.MixedMannaRotationCertificate01
import AFTD.Kb.GameTheoryEconomics.MixedMannaRotationCertificate02
import AFTD.Kb.GameTheoryEconomics.MixedMannaRotationCertificate21
import AFTD.Kb.GameTheoryEconomics.MixedMannaRotationCertificate22
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary

/-!
# mixed_manna_rotation_loss_family

Topic: fair_division   Node: 204d60ad64cc

Provenance: helper lemma. OP-13, arXiv:1807.10684 (two-agent EF1 and integral efficiency). IN-3215, testing joint utility thresholds with a floor on the center of the price square. Helper for not_mixed_manna_half_rotation. OP-13, arXiv:1807.10684. IN-3215. Experiments 86550, 86554, 86580, 86590, 86596, 86603.

For every real n at least 5, there are three real additive rows w on eight items and a square A with MannaBuyer.residual w 0 1 A. At A true true agent 1 fails EF1 toward 0. The pivot values w 2 0 and w 2 1 are 60*n+30 and -(10*n+8). The sum of own utilities at A false false equals 56*n + 22. The sum after swapping the bundles of 0 and 1 and keeping 2 unchanged equals 46*n + 22. There exists an EF1 Pareto-efficient assignment attaining sum 50*n + 22 and meeting the window floors (own levels at 00 for 0, 11 for 1, 10 for 2). Every EF1 Pareto-efficient assignment, even without floors, has sum at most 50*n + 22.
-/

namespace MannaCost
open Finset MannaCycle MannaSplit MixedManna
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 3000
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000


theorem check01 : ∀ i j y d : I, block ![0,1,i,j,y,d,2,2] :=
  mixed_manna_rotation_certificate_01

theorem check02 : ∀ i j y d : I, block ![0,2,i,j,y,d,2,2] :=
  mixed_manna_rotation_certificate_02

theorem check21 : ∀ i j y d : I, block ![2,1,i,j,y,d,2,2] :=
  mixed_manna_rotation_certificate_21

theorem check22 : ∀ i j y d : I, block ![2,2,i,j,y,d,2,2] :=
  mixed_manna_rotation_certificate_22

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
  let sign : G → Bool := fun x => decide (x = 0 ∨ x = 4 ∨ x = 6 ∨ x = 7)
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

theorem levels (s : ℝ) :
    value (v s) (a false false) 0 0 = -2 ∧
    value (v s) (a false false) 1 1 = 13 + (2)*s ∧
    value (v s) (a false false) 2 2 = 291 + (54)*s ∧
    value (v s) (a true true) 1 1 = -45 + (-8)*s ∧
    value (v s) (a true false) 2 2 = -39 + (-6)*s ∧
    value (v s) (a false false) 0 1 = 1 ∧
    value (v s) (a false false) 1 0 = -40 + (-8)*s ∧
    value (v s) e 0 0 = -1 ∧
    value (v s) e 1 1 = -20 + (-4)*s ∧
    value (v s) e 2 2 = 293 + (54)*s ∧
    v s 2 0 = 330 + (60)*s ∧
    v s 2 1 = -58 + (-10)*s := by
  have c : ∀ b, w b (a false false) 0 = (if b then 0 else -2) ∧
      w b (a false false) 1 = (if b then 2 else 13) ∧
      w b (a false false) 2 = (if b then 54 else 291) ∧
      w b (a true true) 1 = (if b then -8 else -45) ∧
      w b (a true false) 2 = (if b then -6 else -39) ∧
      z b 0 (allocation_bundle (a false false) 1) = (if b then 0 else 1) ∧
      z b 1 (allocation_bundle (a false false) 0) = (if b then -8 else -40) ∧
      w b e 0 = (if b then 0 else -1) ∧
      w b e 1 = (if b then -4 else -20) ∧
      w b e 2 = (if b then 54 else 293) ∧
      u b 2 0 = (if b then 60 else 330) ∧
      u b 2 1 = (if b then -10 else -58) := by decide +kernel
  obtain ⟨d,h,i,j,k,l,m,o,p,q,g,t⟩ := c false
  obtain ⟨d',h',i',j',k',l',m',o',p',q',g',t'⟩ := c true
  simp only [cw,d,h,i,j,k,o,p,q,d',h',i',j',k',o',p',q']
  simp only [value,cv,l,m,l',m']
  simp only [v,g,t,g',t']
  norm_num
  ring_nf
  simp

theorem residual (hs : 0 ≤ s) : MannaBuyer.residual (v s) 0 1 a := by
  obtain ⟨x,y,h,_,_,_,hv,_,_,_,p,q⟩ := levels s
  refine ⟨signs hs,square hs,by linarith only [hs,p],by linarith only [hs,q],arrows hs,?_,?_,?_,?_⟩
  · rintro ⟨t,_,_,_,gain,b,_⟩
    by_cases ht : t = 0
    · rw [ht,y,h,p] at b
      linarith only [hs,b]
    have test : ∀ t, t ≠ 0 → u false 0 t ≤ 1 ∧ u true 0 t ≤ 0 := by decide +kernel
    have hn : v s 0 t ≤ 1 := by
      simpa only [v,Int.cast_zero,Int.cast_one,mul_zero,add_zero] using
        liftLe hs (test t ht).1 (test t ht).2
    rw [x,y] at gain
    linarith only [hs,hn,gain]
  · rintro ⟨t,D,ht,_,_,_,_,b,⟨l,_,_⟩,_⟩
    have hh := (square hs).2.2.2.2 false false t 1
    rw [ht] at hh
    rw [h] at b
    rw [x] at l
    linarith only [hs,b,l,hh]
  · intro agg
    let S := ((univ.erase (0:G)).erase 1)
    have t : z false 1 S = -68 ∧ z true 1 S = -14 := by unfold S; decide +kernel
    have b : -(∑ x ∈ S, v s 1 x) ≤ MannaWalk.spread (v s) 0 1 1 := by
      rw [← sum_neg_distrib]
      exact sum_le_sum fun x _ => neg_le_abs _
    rw [cv,t.1,t.2] at b
    have r := agg.2.1
    have eq : v s 1 1 = v s 2 1 := by
      have e : ∀ b, u b 1 1 = u b 2 1 := by decide +kernel
      simp only [v,e]
    rw [eq,q] at r
    norm_num at b
    linarith only [hs,b,r]
  · rintro ⟨H,K,_,ek,_,hk,_⟩
    have hK := hk {0,1} (by decide)
    have k : z false 1 {0,1} = 242 ∧ z true 1 {0,1} = 44 := by decide +kernel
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

theorem checked (hs : 0 ≤ s) (X : Alloc) (high : 272+50*s < ∑ i, value (v s) X i i) :
    weaker X ∧ escapes X := by
  have allok (x : G) : ok x (X x) = true := by
    by_contra hn
    have cert : ∀ t i, ok t i ≠ true →
        u false i t + 30 ≤ u false (a false false t) t ∧
        u true i t + 6 ≤ u true (a false false t) t := by decide +kernel
    have k := liftLe hs (cert x (X x) hn).1 (cert x (X x) hn).2
    simp only [Int.cast_add,Int.cast_ofNat] at k
    have aux : v s (X x) x + 30 + 6*s ≤ v s (a false false x) x := by
      unfold v
      linarith only [k]
    have count : v s (a false false x) x - v s (X x) x ≤
        ∑ t, (v s (a false false t) t - v s (X t) t) :=
      single_le_sum (fun t _ => sub_nonneg.mpr ((square hs).2.2.2.2 false false t (X t))) (mem_univ _)
    rw [sum_sub_distrib,← bills,← bills,Fin.sum_univ_three (fun i => value (v s) (a false false) i i)] at count
    obtain ⟨a0,a1,a2,_⟩ := levels s
    linarith only [count,a0,a1,a2,aux,high]
  have g : ∀ i, ok 0 i = true → i = 0 ∨ i = 2 := by decide +kernel
  have c : ∀ i, ok 1 i = true → i = 1 ∨ i = 2 := by decide +kernel
  have six : ∀ i, ok 6 i = true → i = 2 := by decide +kernel
  have seven : ∀ i, ok 7 i = true → i = 2 := by decide +kernel
  have eq : ![X 0,X 1,X 2,X 3,X 4,X 5,2,2] = X := by
    funext i
    fin_cases i <;> first | rfl | exact (six _ (allok 6)).symm | exact (seven _ (allok 7)).symm
  have b : block X := by
    rw [← eq]
    rcases g _ (allok 0) with hg|hg <;> rcases c _ (allok 1) with hc|hc <;> rw [hg,hc]
    · exact check01 _ _ _ _
    · exact check02 _ _ _ _
    · exact check21 _ _ _ _
    · exact check22 _ _ _ _
  rcases b with ⟨p,q⟩|b
  · have bound := liftLe hs p q
    simp only [total,Int.cast_add,Int.cast_ofNat] at bound
    rw [Fin.sum_univ_three,cw,cw,cw] at high
    linarith only [bound,high]
  exact b

theorem efficient_e (hs : 0 ≤ s) : efficient (v s) e := by
  rintro ⟨X,h,⟨j,hj⟩⟩
  have t : (∑ i, value (v s) e i i) < ∑ i, value (v s) X i i :=
    sum_lt_sum (fun i _ => h i) ⟨j,mem_univ _,hj⟩
  obtain ⟨_,_,_,_,_,_,_,e0,e1,e2,_⟩ := levels s
  have he : (∑ i, value (v s) e i i) = 272+50*s := by
    rw [Fin.sum_univ_three]
    linarith
  rw [he] at t
  have hw := (checked hs X t).1
  rcases hw with ⟨i,b,c⟩|t
  · apply (not_lt_of_ge (h i))
    rw [cw,cw]
    exact liftLt hs b c
  · apply (not_le_of_gt hj)
    rw [cw,cw]
    exact liftLe hs (t false j) (t true j)


theorem best (hs : 0 ≤ s) (X : Alloc) (hf : fair (v s) X) (hp : efficient (v s) X) :
    (∑ i, value (v s) X i i) ≤ 272+50*s := by
  by_contra! high
  have good (i j) : ¬ bad X i j := by
    intro h
    have hh := fail_of hs X i j h
    rcases hf i j with t|⟨x,hx,t⟩
    · exact (not_lt_of_ge t) hh.1
    exact (not_lt_of_ge t) (hh.2 x hx)
  have no (Y : Alloc) : ¬ improves X Y := by
    rintro ⟨h,⟨i,p,q⟩⟩
    apply hp
    refine ⟨Y,?_,i,?_⟩
    · intro j
      rw [cw,cw]
      exact liftLe hs (h false j) (h true j)
    rw [cw,cw]
    exact liftLt hs p q
  have h := (checked hs X high).2
  simp only [escapes,good,no,or_false] at h

end MannaCost
open MixedManna MannaCost

theorem mixed_manna_rotation_loss_family (n : ℝ) (hn : 5 ≤ n) :
    ∃ (w : Fin 3 → Fin 8 → ℝ) (A : MannaWindow.Corners 8),
      MannaBuyer.residual w 0 1 A ∧ MannaSplit.fails w (A true true) 1 0 ∧
      w 2 0 = 60*n+30 ∧ w 2 1 = -(10*n+8) ∧
      (∑ i, MixedManna.value w (A false false) i i) = 56*n + 22 ∧
      MixedManna.value w (A false false) 0 1 + MixedManna.value w (A false false) 1 0 +
        MixedManna.value w (A false false) 2 2 = 46*n + 22 ∧
      (∃ E, MixedManna.fair w E ∧ MixedManna.efficient w E ∧
        MixedManna.value w (A false false) 0 0 ≤ MixedManna.value w E 0 0 ∧
        MixedManna.value w (A true true) 1 1 ≤ MixedManna.value w E 1 1 ∧
        MixedManna.value w (A true false) 2 2 ≤ MixedManna.value w E 2 2 ∧
        (∑ i, MixedManna.value w E i i) = 50*n + 22) ∧
      ∀ B, MixedManna.fair w B → MixedManna.efficient w B →
        (∑ i, MixedManna.value w B i i) ≤ 50*n + 22 := by
  let s := n - 5
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have sn : n = s + 5 := by dsimp [s]; ring
  obtain ⟨x,y,h,r,t,b,c,xE,yE,hE,p,q⟩ := levels s
  refine ⟨v s,a,residual hs,fail_of hs _ _ _ (by unfold bad; decide +kernel),
    by linarith,by linarith,?_,?_,⟨e,fair_e hs,efficient_e hs,by linarith,by linarith,by linarith,?_⟩,?_⟩
  · rw [Fin.sum_univ_three]
    linarith
  · linarith
  · rw [Fin.sum_univ_three]
    linarith
  intro B hf hp
  linarith [MannaCost.best hs B hf hp]
