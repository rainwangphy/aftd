import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mixed_manna_price_loss_family

Topic: fair_division   Node: 1dccaa97baf0

Provenance: original. Related work: OP-13, arXiv:1807.10684. After the strict loss obstruction 84107, the weak floor test of 84200 and the nine-item scaling experiments 84332 and 84337.

For a profile of three real additive utility rows, use four complete assignments indexed by bits a,b. Item g goes to agent 0 if a=1 and otherwise to 2. A distinct c goes to agent 1 if b=1 and otherwise to 2. All other owners stay fixed. Each item goes to a maximizing agent at all four assignments and has weakly common signs across the three agents, all nonnegative or all nonpositive. Write i to j for strict envy by i toward j persisting after every single deletion from their two bundles. Require a failure 0 to 1 in 00, one toward 2 in 01, one from 2 in 10, and one of these three cases. In 11 there is a failure 1 to 0, or there are failures 1 to 2 in 11 and 2 to 0 in 10, or there are failures 2 to 0 in 11 and 1 to 2 in 01. For every real P at least 2000 there exists such a profile on nine items, with g item 0 and c item 1 worth P and −30 respectively to agent 2. Measure loss as own utility at 00 minus own utility under a new assignment. There is a complete EF1 Pareto-efficient assignment meeting the own utility floors of agents 0,1,2 at 00,11,10 respectively and incurring losses 16 for 1 and P/10 − 9 for 2. Under every complete EF1 Pareto-efficient assignment with no loss for 0 and loss at most P/10 for 1, the loss for 2 is at least P/10 − 9.
-/

namespace MannaScale
open Finset MannaCycle MannaSplit MixedManna
abbrev I := Fin 3
abbrev G := Fin 9
abbrev Alloc := G → I
def u : Bool → I → G → ℤ
  | false => ![![2000,-30,4,4,1600,1095,-1300,-696,-671],
               ![1000,-30,8,8,1200,1000,-1300,-696,-671],
               ![2000,-30,6,6,1600,1096,-1300,-696,-671]]
  | true => ![![20,0,0,0,16,11,-13,-7,-7],
              ![10,0,0,0,12,10,-13,-7,-7],
              ![20,0,0,0,16,11,-13,-7,-7]]
def a : MannaWindow.Corners 9 := fun r s =>
  ![if r then 0 else 2, if s then 1 else 2, 1, 1, 2, 2, 2, 2, 2]
def e : Alloc := ![2,0,2,2,0,2,2,0,0]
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

def better (X Y : Alloc) : Prop :=
  (∀ b i, w b X i ≤ w b Y i) ∧ ∃ i, w false X i < w false Y i

def weaker (X : Alloc) : Prop :=
  (∃ i, w false X i < w false e i ∧ w true X i ≤ w true e i) ∨
  (∀ b i, w b X i ≤ w b e i)

def block (X : Alloc) : Prop :=
  weaker X ∧ ((w false X 0 < 0 ∧ w true X 0 ≤ 0) ∨
    (w false X 2 ≤ 1808 ∧ w true X 2 ≤ 18) ∨
    bad X 1 2 ∨ bad X 0 1 ∨ bad X 0 2 ∨
    better X ![0,X 1,X 2,X 3,2,2,0,2,0] ∨
    better X ![0,X 1,2,X 3,2,2,0,0,2] ∨ better X ![0,X 1,X 2,2,2,2,0,0,2])

set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 3000
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000

theorem checkA : ∀ c k l : I, block ![0,c,k,l,2,2,0,0,2] ∧ block ![0,c,k,l,2,2,0,2,0] := by
  unfold block weaker better bad
  decide +kernel

theorem checkB : ∀ c k l : I, block ![2,c,k,l,0,0,0,0,0] ∧ block ![2,c,k,l,2,2,2,2,2] := by
  unfold block weaker better bad
  decide +kernel

theorem checkC : ∀ c k l : I, block ![2,c,k,l,0,2,2,0,0] ∧ block ![2,c,k,l,1,2,2,1,1] := by
  unfold block weaker better bad
  decide +kernel

def leading (g f h p q r i : I) : ℤ :=
  (if g = i then u true i 0 else 0) +
  (if f = i then u true i 4 else 0) +
  (if h = i then u true i 5 else 0) +
  (if p = i then u true i 6 else 0) +
  (if q = i then u true i 7 else 0) +
  (if r = i then u true i 8 else 0)

theorem leading_w (X : Alloc) (i : I) :
    w true X i = leading (X 0) (X 4) (X 5) (X 6) (X 7) (X 8) i := by
  have hz : ∀ i, u true i 1 = 0 ∧ u true i 2 = 0 ∧ u true i 3 = 0 := by decide
  obtain ⟨h₁,h₂,h₃⟩ := hz i
  simp [leading,w,z,allocation_bundle,sum_filter,Fin.sum_univ_succ,h₁,h₂,h₃,add_assoc]

theorem patterns : ∀ g f h p q r : I,
    0 ≤ leading g f h p q r 0 → -2 ≤ leading g f h p q r 1 → 18 ≤ leading g f h p q r 2 →
    (g,f,h,p,q,r) = (0,2,2,0,0,2) ∨ (g,f,h,p,q,r) = (0,2,2,0,2,0) ∨
    (g,f,h,p,q,r) = (2,0,0,0,0,0) ∨ (g,f,h,p,q,r) = (2,2,2,2,2,2) ∨
    (g,f,h,p,q,r) = (2,0,2,2,0,0) ∨ (g,f,h,p,q,r) = (2,1,2,2,1,1) := by
  decide +kernel

theorem checked (X : Alloc)
    (h0 : 0 ≤ w true X 0) (h1 : -2 ≤ w true X 1) (h2 : 18 ≤ w true X 2) : block X := by
  rw [leading_w] at h0 h1 h2
  have hp := patterns _ _ _ _ _ _ h0 h1 h2
  have he : X = ![X 0,X 1,X 2,X 3,X 4,X 5,X 6,X 7,X 8] := by funext i; fin_cases i <;> rfl
  rw [he]
  simp only [Prod.mk.injEq] at hp
  rcases hp with h|h|h|h|h|h <;> rcases h with ⟨a0,a4,a5,a6,a7,a8⟩ <;> rw [a0,a4,a5,a6,a7,a8]
  · exact (checkA _ _ _).1
  · exact (checkA _ _ _).2
  · exact (checkB _ _ _).1
  · exact (checkB _ _ _).2
  · exact (checkC _ _ _).1
  · exact (checkC _ _ _).2

def cap : G → ℤ := ![0,0,8,8,0,0,0,4,29]
theorem upper (X : Alloc) (i : I) : w false X i ≤ 100 * w true X i + 49 := by
  have point : ∀ i x, u false i x ≤ 100 * u true i x + cap x := by decide +kernel
  have nn : ∀ x, 0 ≤ cap x := by decide +kernel
  have total : ∑ x, cap x = 49 := by decide +kernel
  unfold w z
  rw [mul_sum, ← total]
  apply le_trans _ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
    (subset_univ (allocation_bundle X i)) (fun x _ _ => nn x)))
  rw [← sum_add_distrib]
  exact sum_le_sum fun x _ => point i x

variable {s : ℝ}
theorem liftLe (hs : 0 ≤ s) {a b c d : ℤ} (h : a ≤ c) (k : b ≤ d) :
    (a : ℝ) + s * b ≤ c + s * d :=
  add_le_add (by exact_mod_cast h) (mul_le_mul_of_nonneg_left (by exact_mod_cast k) hs)

theorem liftLt (hs : 0 ≤ s) {a b c d : ℤ} (h : a < c) (k : b ≤ d) :
    (a : ℝ) + s * b < c + s * d :=
  add_lt_add_of_lt_of_le (by exact_mod_cast h) (mul_le_mul_of_nonneg_left (by exact_mod_cast k) hs)

theorem low (hs : 0 ≤ s) (X : Alloc) (i : I) (q : ℤ) (h : 100 * (q : ℝ) ≤ value (v s) X i i - s * q) :
    q ≤ w true X i := by
  by_contra! t
  have f : w false X i < 100 * q := by have := upper X i; omega
  have k := liftLt hs f t.le
  rw [cw] at h
  push_cast at k
  linarith

theorem classified (hs : 0 ≤ s) (X : Alloc) (h0 : 0 ≤ value (v s) X 0 0)
    (h1 : -(200 + 2*s) ≤ value (v s) X 1 1)
    (h2 : 1808 + 18*s ≤ value (v s) X 2 2) : block X := by
  apply checked X <;> apply low hs <;> norm_num <;> linarith

theorem fail_of (hs : 0 ≤ s) (X : Alloc) (i j : I) (h : bad X i j) : fails (v s) X i j := by
  unfold fails value
  simp only [cv]
  exact ⟨liftLt hs h.1.1 h.1.2, fun x hx => liftLt hs (h.2 x hx).1 (h.2 x hx).2⟩

theorem signs (hs : 0 ≤ s) : same (v s) := by
  let sign : G → Bool := fun x => decide (x ≠ 1 ∧ x < 6)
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
  refine ⟨?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;> apply fail_of hs <;> unfold bad <;> decide +kernel

theorem prices (s : ℝ) : v s 2 0 = 2000 + s * 20 ∧ v s 2 1 = -30 := by
  have h : u false 2 0 = 2000 ∧ u true 2 0 = 20 ∧ u false 2 1 = -30 ∧ u true 2 1 = 0 := by decide
  obtain ⟨g,G,c,C⟩ := h
  simp [v,g,G,c,C]

theorem levels (s : ℝ) : value (v s) (a false false) 0 0 = 0 ∧
    value (v s) (a false false) 1 1 = 16 ∧ value (v s) (a false false) 2 2 = 1999 + 20*s ∧
    value (v s) (a true true) 1 1 = -14 ∧ value (v s) (a true false) 2 2 = -1 ∧
    value (v s) e 0 0 = 203 + 2*s ∧ value (v s) e 1 1 = 0 ∧ value (v s) e 2 2 = 1808 + 18*s := by
  have h : w false (a false false) 0 = 0 ∧ w true (a false false) 0 = 0 ∧
      w false (a false false) 1 = 16 ∧ w true (a false false) 1 = 0 ∧
      w false (a false false) 2 = 1999 ∧ w true (a false false) 2 = 20 ∧
      w false (a true true) 1 = -14 ∧ w true (a true true) 1 = 0 ∧
      w false (a true false) 2 = -1 ∧ w true (a true false) 2 = 0 ∧
      w false e 0 = 203 ∧ w true e 0 = 2 ∧ w false e 1 = 0 ∧ w true e 1 = 0 ∧
      w false e 2 = 1808 ∧ w true e 2 = 18 := by decide +kernel
  obtain ⟨b,c,d,f,g,h,i,j,k,l,m,n,o,p,q,r⟩ := h
  simp [cw,b,c,d,f,g,h,i,j,k,l,m,n,o,p,q,r,mul_comm]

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

theorem efficient_e (hs : 0 ≤ s) : efficient (v s) e := by
  rintro ⟨X,h,⟨j,hj⟩⟩
  obtain ⟨_,_,_,_,_,c0,c1,c2⟩ := levels s
  have k0 := h 0
  have k1 := h 1
  have k2 := h 2
  have hw := (classified hs X (by linarith) (by linarith) (by linarith)).1
  rcases hw with ⟨i,b,c⟩|t
  · apply (not_lt_of_ge (h i))
    rw [cw,cw]
    exact liftLt hs b c
  · apply (not_le_of_gt hj)
    rw [cw,cw]
    exact liftLe hs (t false j) (t true j)

theorem optimal (hs : 0 ≤ s) (X : Alloc) (hf : fair (v s) X) (hp : efficient (v s) X)
    (h0 : 0 ≤ value (v s) X 0 0) (h1 : -(200 + 2*s) ≤ value (v s) X 1 1) :
    value (v s) X 2 2 ≤ 1808 + 18*s := by
  by_contra! high
  have good (i j) : ¬ bad X i j := by
    intro h
    have hh := fail_of hs X i j h
    rcases hf i j with t|⟨x,hx,t⟩
    · exact (not_lt_of_ge t) hh.1
    exact (not_lt_of_ge t) (hh.2 x hx)
  have nd (Y) : ¬ better X Y := by
    rintro ⟨hw,i,hi⟩
    apply hp
    refine ⟨Y,?_,i,?_⟩
    · intro j
      rw [cw,cw]
      exact liftLe hs (hw false j) (hw true j)
    rw [cw,cw]
    exact liftLt hs hi (hw true i)
  have stop := (classified hs X h0 h1 high.le).2
  simp only [good,nd,or_false] at stop
  rcases stop with ⟨b,c⟩|⟨b,c⟩
  · apply (not_lt_of_ge h0)
    rw [cw]
    simpa only [Int.cast_zero,mul_zero,add_zero] using liftLt hs b c
  · apply (not_le_of_gt high)
    rw [cw]
    simpa only [Int.cast_ofNat,mul_comm] using liftLe hs b c
end MannaScale

open MannaScale

theorem mixed_manna_price_loss_family (P : ℝ) (hP : 2000 ≤ P) :
    ∃ (u : Fin 3 → Fin 9 → ℝ) (A : MannaWindow.Corners 9),
      MannaCycle.same u ∧ MannaWindow.cell u 0 1 A ∧ u 2 0 = P ∧ u 2 1 = -30 ∧
      MannaWindow.pattern u A ∧
      (∃ B, MixedManna.fair u B ∧ MixedManna.efficient u B ∧
        MixedManna.value u (A false false) 0 0 ≤ MixedManna.value u B 0 0 ∧
        MixedManna.value u (A true true) 1 1 ≤ MixedManna.value u B 1 1 ∧
        MixedManna.value u (A true false) 2 2 ≤ MixedManna.value u B 2 2 ∧
        MixedManna.value u (A false false) 1 1 - MixedManna.value u B 1 1 = 16 ∧
        MixedManna.value u (A false false) 2 2 - MixedManna.value u B 2 2 = P/10 - 9) ∧
      ∀ B, MixedManna.fair u B → MixedManna.efficient u B →
        MixedManna.value u (A false false) 0 0 ≤ MixedManna.value u B 0 0 →
        MixedManna.value u (A false false) 1 1 - MixedManna.value u B 1 1 ≤ P/10 →
        P/10 - 9 ≤ MixedManna.value u (A false false) 2 2 - MixedManna.value u B 2 2 := by
  let s := (P - 2000)/20
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have eq : P = 2000 + s * 20 := by dsimp [s]; ring
  obtain ⟨x,y,h,b,c,x',y',h'⟩ := levels s
  refine ⟨v s,a,signs hs,square hs,(prices s).1.trans eq.symm,(prices s).2,arrows hs,
    ⟨e,fair_e hs,efficient_e hs,?_,?_,?_,?_,?_⟩,?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  intro B f p hx hy
  have best := optimal hs B f p (by linarith) (by linarith)
  linarith
