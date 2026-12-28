import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary

/-!
# mixed_manna_price_full_chore_loss

Topic: fair_division   Node: e1239e3031c9

Provenance: original. Related work: OP-13, arXiv:1807.10684. Directional cut search J-3155 (84551), variable endpoint experiments 84563–84567, 84569.

For a profile of three real additive utility rows, use four complete assignments indexed by bits a,b. Item g goes to agent 0 if a=1 and otherwise to 2. A distinct c goes to agent 1 if b=1 and otherwise to 2. All other owners stay fixed. Each item goes to a maximizing agent at all four assignments and has weakly common signs across the three agents, all nonnegative or all nonpositive. Write i to j for strict envy by i toward j persisting after every single deletion from their two bundles. Require a failure 0 to 1 in 00, one toward 2 in 01, one from 2 in 10, and one of these three cases. In 11 there is a failure 1 to 0, or there are failures 1 to 2 in 11 and 2 to 0 in 10, or there are failures 2 to 0 in 11 and 1 to 2 in 01. The floors for agents 0, 1 and 2 are their own utilities at 00, 11 and 10 respectively. For every real Q at least 10, there is such a profile with five items, g item 0 and c item 1 worth 11Q/10 and −Q to agent 2, with identical values for items 2 and 3 in every row. Measure loss as own utility at 00 minus own utility at a new assignment. Every complete EF1 Pareto-efficient assignment that keeps agent 0 at least at its own 00 utility gives agent 1 a loss of at least Q−1. Some complete EF1 Pareto-efficient assignment meeting the floors gives 1 exactly that loss and strictly improves both agents 0 and 2 over 00.
-/

namespace MannaEnd
open Finset MannaCycle MannaSplit MixedManna
abbrev I := Fin 3
abbrev G := Fin 5
abbrev Alloc := G → I

def u : Bool → I → G → ℤ
  | false => ![![11,-40,-1,-1,-40],![10,-10,-40,-40,-9],![11,-10,-3,-3,-9]]
  | true => ![![11,-40,-1,-1,-40],![10,-10,-40,-40,-10],![11,-10,-3,-3,-9]]
def a : MannaWindow.Corners 5 := fun r s =>
  ![if r then 0 else 2, if s then 1 else 2, 0, 0, 2]
def e : Alloc := ![2,2,2,2,1]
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
  weaker X ∧ ((w false X 0 < -2 ∧ w true X 0 ≤ -2) ∨
    (w false X 1 ≤ -9 ∧ w true X 1 ≤ -10) ∨
    bad X 0 1 ∨ bad X 2 1 ∨ better X ![2,2,X 2,X 3,2])

set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 3000
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000


theorem check : ∀ g c i j k : I, block ![g,c,i,j,k] := by
  unfold block weaker better bad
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
  refine ⟨?_, Or.inr ?_, Or.inl ?_, Or.inr (Or.inr ⟨?_,?_⟩)⟩ <;> apply fail_of hs <;> unfold bad <;> decide +kernel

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

  have hw := (checked X).1
  rcases hw with ⟨i,b,c⟩|t
  · apply (not_lt_of_ge (h i))
    rw [cw,cw]
    exact liftLt hs b c
  · apply (not_le_of_gt hj)
    rw [cw,cw]
    exact liftLe hs (t false j) (t true j)


theorem optimal (hs : 0 ≤ s) (X : Alloc) (hf : fair (v s) X) (hp : efficient (v s) X)
    (h0 : -2 + s * (-2) ≤ value (v s) X 0 0) :
    value (v s) X 1 1 ≤ -9 + s * (-10) := by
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

  have stop := (checked X).2
  simp only [good,nd,or_false] at stop
  rcases stop with ⟨b,c⟩|⟨b,c⟩
  · apply False.elim
    apply (not_lt_of_ge h0)
    rw [cw]
    simpa only [Int.cast_neg,Int.cast_ofNat] using liftLt hs b c
  rw [cw]
  simpa only [Int.cast_neg,Int.cast_ofNat] using liftLe hs b c

theorem levels (s : ℝ) :
    value (v s) (a false false) 0 0 = -2 + s * (-2) ∧
    value (v s) (a false false) 1 1 = 0 ∧
    value (v s) (a false false) 2 2 = -8 + s * (-8) ∧
    value (v s) (a true true) 1 1 = -10 + s * (-10) ∧
    value (v s) (a true false) 2 2 = -19 + s * (-19) ∧
    value (v s) e 0 0 = 0 ∧ value (v s) e 1 1 = -9 + s * (-10) ∧
    value (v s) e 2 2 = -5 + s * (-5) := by
  have c : ∀ b, w b (a false false) 0 = -2 ∧ w b (a false false) 1 = 0 ∧
      w b (a false false) 2 = -8 ∧ w b (a true true) 1 = -10 ∧
      w b (a true false) 2 = -19 ∧ w b e 0 = 0 ∧ w b e 1 = (if b then -10 else -9) ∧
      w b e 2 = -5 := by decide +kernel
  obtain ⟨d,f,h,i,j,k,l,m⟩ := c false
  obtain ⟨d',f',h',i',j',k',l',m'⟩ := c true
  simp [cw,d,f,h,i,j,k,l,m,d',f',h',i',j',k',l',m']

end MannaEnd
open MannaEnd MixedManna

theorem mixed_manna_price_full_chore_loss (Q : ℝ) (hQ : 10 ≤ Q) :
    ∃ (w : Fin 3 → Fin 5 → ℝ) (A : MannaWindow.Corners 5),
      MannaCycle.same w ∧ MannaWindow.cell w 0 1 A ∧
      w 2 0 = 11 * Q / 10 ∧ w 2 1 = -Q ∧ MannaWindow.pattern w A ∧
      (∀ i, w i 2 = w i 3) ∧
      (∃ X, MixedManna.fair w X ∧ MixedManna.efficient w X ∧
        MixedManna.value w (A false false) 0 0 < MixedManna.value w X 0 0 ∧
        MixedManna.value w (A true true) 1 1 ≤ MixedManna.value w X 1 1 ∧
        MixedManna.value w (A true false) 2 2 ≤ MixedManna.value w X 2 2 ∧
        MixedManna.value w (A false false) 2 2 < MixedManna.value w X 2 2 ∧
        MixedManna.value w (A false false) 1 1 - MixedManna.value w X 1 1 = Q - 1) ∧
      ∀ X, MixedManna.fair w X → MixedManna.efficient w X →
        MixedManna.value w (A false false) 0 0 ≤ MixedManna.value w X 0 0 →
        Q - 1 ≤ MixedManna.value w (A false false) 1 1 - MixedManna.value w X 1 1 := by
  let s := Q/10 - 1
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have q : Q = 10 + 10*s := by dsimp [s]; ring
  have pv : ∀ b, u b 2 0 = 11 ∧ u b 2 1 = -10 ∧ ∀ i, u b i 2 = u b i 3 := by decide
  obtain ⟨x,y,z,b,c,x',y',z'⟩ := levels s
  refine ⟨v s,a,signs hs,square hs,?_,?_,arrows hs,?_,?_,?_⟩
  · simp only [v,(pv false).1,(pv true).1,Int.cast_ofNat]
    linarith
  · simp only [v,(pv false).2.1,(pv true).2.1,Int.cast_neg,Int.cast_ofNat]
    linarith
  · intro i
    simp only [v,(pv false).2.2 i,(pv true).2.2 i]
  · refine ⟨e,fair_e hs,efficient_e hs,?_,?_,?_,?_,?_⟩ <;> linarith
  intro X h p l
  rw [x] at l
  have t := optimal hs X h p l
  linarith
