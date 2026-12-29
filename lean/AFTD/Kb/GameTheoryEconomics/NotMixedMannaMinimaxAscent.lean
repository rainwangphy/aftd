import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfMinimax
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowPayer
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimaxFrontier
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# not_mixed_manna_minimax_ascent

Topic: fair_division   Node: 81e9a568576b

Provenance: original. Related work: OP-13, arXiv:1807.10684. IN-3298. The minimax start and sufficiency are in ef1_po_mixed_manna_three_of_minimax. Fixed cutoffs and unprotected starting points fail separately in 89008 and 89051. Test the maximum over stages retaining all ties.

The following universal assertion is false. Take any finite number m of items and three additive real rows with weakly common signs on each item and no assignment giving all agents nonnegative utility. A stage is a complete Pareto efficient assignment A such that (1) agent 2 gets at least the minimum over three-way partitions of the largest part in its row, (2) any EF1 failure has source 2, (3) each of 0 and 1 gets strictly more than at every assignment, even inefficient, where that agent fails the EF1 comparison toward the other and 2 gets at least its utility at A. The cutoffs in (3) use the actual utility at A. Among the stages maximizing the utility of 2 there exists a stage satisfying EF1. Equivalently at each maximum a fair stage exists with the same utility for 2. Here EF1 allows deletion of at most one item in total from the two compared bundles.
-/

namespace MannaMany
open MannaBoundary MannaCycle MannaSplit MannaGuarantee MixedManna Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3000

abbrev I := Fin 3
abbrev G := Fin 27
abbrev Alloc := G → I

def y (x : G) : ℤ := if x.val < 18 then 1 else 0
def h (x : G) : ℤ := if 18 ≤ x.val ∧ x.val < 26 then 1 else 0
def g (x : G) : ℤ := if x = 26 then 1 else 0
def cost (i : I) (x : G) : ℤ :=
  if i = 0 then 20*y x + 21*h x + 170*g x else
  if i = 1 then y x + h x + 30*g x else y x + 11*h x + 11*g x
noncomputable def v (i : I) (x : G) : ℝ := -(cost i x : ℝ)
def count (B : Alloc) (l : I) (d : G → ℤ) := ∑ x ∈ allocation_bundle B l, d x
def Y (B : Alloc) (i : I) := count B i y
def H (B : Alloc) (i : I) := count B i h
def Z (B : Alloc) (i : I) := count B i g
def q (B : Alloc) (i j : I) := count B j (cost i)
def c (B : Alloc) (i : I) := q B i i
def A (x : G) : I := if x.val < 10 then 2 else if x.val < 18 then 0 else 1
def E (x : G) : I := if x = 26 then 0 else 1
def W (a b : ℕ) (x : G) : I := if x.val < a then 2 else if x.val < b then 0 else 1

theorem total (B : Alloc) (d : G → ℤ) :
    count B 0 d + count B 1 d + count B 2 d = ∑ x, d x := by
  rw [← Fin.sum_univ_three (fun i => count B i d)]
  simp only [count,allocation_bundle,sum_filter]
  rw [sum_comm]
  simp

theorem pos (B : Alloc) (i : I) : 0 ≤ Y B i ∧ 0 ≤ H B i ∧ 0 ≤ Z B i := by
  unfold Y H Z count
  exact ⟨sum_nonneg (fun _ _ => by unfold y; split <;> decide),
    sum_nonneg (fun _ _ => by unfold h; split <;> decide),
    sum_nonneg (fun _ _ => by unfold g; split <;> decide)⟩

theorem big (B : Alloc) (i : I) : Z B i = if B 26 = i then 1 else 0 := by
  simp [Z,count,g,allocation_bundle]

theorem bill (B : Alloc) (i : I) :
    q B 0 i = 20*Y B i + 21*H B i + 170*Z B i ∧
    q B 1 i = Y B i + H B i + 30*Z B i ∧
    q B 2 i = Y B i + 11*H B i + 11*Z B i := by
  simp [q,Y,H,Z,count,cost,sum_add_distrib,mul_sum]

theorem value_eq (B : Alloc) (i j : I) : value v B i j = -(q B i j : ℝ) := by
  simp [value,v,q,count]

theorem order (B D : Alloc) (i : I) : own v i B ≤ own v i D ↔ c D i ≤ c B i := by
  simp only [own,c,value_eq,neg_le_neg_iff,Int.cast_le]

theorem eqA : c A 0 = 160 ∧ c A 1 = 38 ∧ c A 2 = 10 := by decide +kernel
theorem eqE : c E 0 = 170 ∧ c E 1 = 26 ∧ c E 2 = 0 := by decide +kernel

theorem ban (B D : Alloc) (b : efficient v B)
    (p : c D 0 ≤ c B 0) (r : c D 1 ≤ c B 1) (s : c D 2 ≤ c B 2) : c B 0 ≤ c D 0 := by
  by_contra! lt
  apply b
  refine ⟨D,?_,0,lt_of_not_ge (fun l => lt.not_ge ((order D B 0).mp l))⟩
  intro i
  apply (order B D i).mpr
  fin_cases i
  · exact p
  · exact r
  exact s

structure High (B : Alloc) : Prop where
  n : c B 2 = Y B 2
  bound : Y B 2 ≤ 10
  pos : 0 ≤ Y B 2
  left : 0 ≤ H B 0
  right : 0 ≤ H B 1
  cnt : Y B 0 + H B 0 + (Y B 1 + H B 1) + Y B 2 = 26
  green : Y B 0 + Y B 1 + Y B 2 = 18
  debt : Z B 0 + Z B 1 = 1
  big0 : 0 ≤ Z B 0
  big1 : 0 ≤ Z B 1
  m0 : 0 ≤ Y B 0
  m1 : 0 ≤ Y B 1
  b0 : c B 0 = 20*(Y B 0 + H B 0) + H B 0 + 170*Z B 0
  b1 : c B 1 = Y B 1 + H B 1 + 30*Z B 1
  to0 : q B 1 0 = Y B 0 + H B 0 + 30*Z B 0
  to2 : q B 1 2 = Y B 2
  to1 : q B 0 1 = 20*(Y B 1 + H B 1) + H B 1 + 170*Z B 1
  from2 : q B 2 0 = Y B 0 + 11*H B 0 + 11*Z B 0
  free : Z B 2 = 0

theorem high (B : Alloc) (b : c B 2 ≤ 10) : High B := by
  have yg : Y B 0 + Y B 1 + Y B 2 = 18 := (total B y).trans (by decide +kernel)
  have hg : H B 0 + H B 1 + H B 2 = 8 := (total B h).trans (by decide +kernel)
  have gg : Z B 0 + Z B 1 + Z B 2 = 1 := (total B g).trans (by decide +kernel)
  have p0 := pos B 0
  have p1 := pos B 1
  have p2 := pos B 2
  have x0 := bill B 0
  have x1 := bill B 1
  have x2 := bill B 2
  constructor <;> simp only [c] at * <;> omega

theorem efficientA : efficient v A := by
  rintro ⟨B,m,i,r⟩
  have p := (order A B 0).mp (m 0)
  have q := (order A B 1).mp (m 1)
  have z := (order A B 2).mp (m 2)
  obtain ⟨a0,a1,a2⟩ := eqA
  have hb := high B (z.trans a2.le)
  cases hb
  apply r.not_ge
  apply (order B A i).mpr
  fin_cases i
  · change c A 0 ≤ c B 0; omega
  · change c A 1 ≤ c B 1; omega
  change c A 2 ≤ c B 2; omega

end MannaMany

namespace MannaMany
open MannaBoundary MannaCycle MannaSplit MannaGuarantee MixedManna Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3000

def bad (B : Alloc) (i j : I) : Prop :=
  q B i j < c B i ∧ ∀ t, q B i j - (if B t = j then cost i t else 0) <
    c B i - (if B t = i then cost i t else 0)

theorem iffBad (B : Alloc) (i j : I) : fails v B i j ↔ bad B i j := by
  have lift (a b : ℤ) : a < b ↔ (a : ℝ) < (b : ℝ) := by simp
  constructor
  · intro f
    have r := f.1
    rw [value_eq,value_eq] at r
    refine ⟨?_,?_⟩
    · simpa only [c,neg_lt_neg_iff,Int.cast_lt] using r
    intro t
    have w := MannaPayer.eraseFail v B i j f t
    rw [value_eq,value_eq] at w
    unfold v at w
    unfold c
    apply (lift _ _).mpr
    split_ifs at w ⊢ <;> push_cast <;> linarith only [w]
  rintro ⟨r,h⟩
  constructor
  · rw [value_eq,value_eq,neg_lt_neg_iff,Int.cast_lt]
    exact r
  intro t _
  rw [erase_value,erase_value,value_eq,value_eq]
  unfold v
  have y := h t
  unfold c at y
  have r := (lift _ _).mp y
  split_ifs at r ⊢ <;> push_cast at r <;> linarith only [r]

theorem debt (B : Alloc) (i j : I) (p : fails v B i j) : q B i j < c B i :=
  ((iffBad B i j).mp p).1

theorem fixed (B : Alloc) (i j : I) (d : ℤ)
    (pos : 0 ≤ d) (low : ∀ x, 0 ≤ cost i x)
    (bound : ∀ x, B x = i → cost i x ≤ d)
    (z : ¬ fails v B i j) : c B i ≤ q B i j + d := by
  by_contra! he
  apply z
  apply (iffBad B i j).mpr
  refine ⟨by omega,?_⟩
  intro t
  have l := low t
  have h : (if B t = i then cost i t else 0) ≤ d := by
    split
    · exact bound t ‹_›
    exact pos
  have l' : 0 ≤ (if B t = j then cost i t else 0) := by split <;> omega
  omega

theorem clearA0 (B : Alloc) (p : own v 2 A ≤ own v 2 B) (f : fails v B 0 1) :
    own v 0 B < own v 0 A := by
  by_contra! z
  have t := (order A B 0).mp z
  have e := debt B 0 1 f
  have g := high B (((order A B 2).mp p).trans eqA.2.2.le)
  have a := eqA.1
  cases g
  omega

theorem clearA1 (B : Alloc) (p : own v 2 A ≤ own v 2 B) (f : fails v B 1 0) :
    own v 1 B < own v 1 A := by
  by_contra! z
  have t := (order A B 1).mp z
  obtain ⟨e,l⟩ := (iffBad B 1 0).mp f
  have g := high B (((order A B 2).mp p).trans eqA.2.2.le)
  have a := eqA.2.1
  have y := l 26
  have ct : cost 1 26 = 30 := by decide
  rw [ct] at y
  have l0 := big B 0
  have l1 := big B 1
  cases g
  split_ifs at l0 l1 y <;> omega

theorem startA : stage v A := by
  have ok : ∀ i j, bad A i j → i = 2 := by unfold bad; decide +kernel
  have m : ∀ l, c A 2 ≤ q (W 10 19) 2 l := by decide +kernel
  refine ⟨efficientA,⟨le_rfl,clearA0,clearA1⟩,⟨W 10 19,?_⟩,fun i j f => ok i j ((iffBad A i j).mp f)⟩
  intro l
  simp only [own,value_eq,neg_le_neg_iff,Int.cast_le]
  exact m l

theorem wits :
    (bad (W 10 23) 0 1 ∧ c (W 10 23) 0 = 265 ∧ c (W 10 23) 2 = 10) ∧
    (bad (W 8 22) 0 1 ∧ c (W 8 22) 0 = 284 ∧ c (W 8 22) 2 = 8) ∧
    (bad (W 0 18) 0 1 ∧ c (W 0 18) 0 = 360 ∧ c (W 0 18) 2 = 0) := by
  unfold bad
  decide +kernel

theorem block (B : Alloc) (b : stage v B) (p : own v 2 A ≤ own v 2 B) :
    own v 2 B ≤ own v 2 A ∧ fails v B 2 0 := by
  have z := (order A B 2).mp p
  obtain ⟨a0,a1,a2⟩ := eqA
  obtain ⟨e0,e1,e2⟩ := eqE
  have g := high B (z.trans a2.le)
  have ht := g.free
  have no (j) : ¬ fails v B 1 j := fun f =>
    (by decide : (1:I) ≠ 2) (b.2.2.2 1 j f)
  have cap := fixed B 1 0 30 (by decide) (by decide +kernel)
    (fun x _ => (show ∀ x, cost 1 x ≤ 30 by decide +kernel) x) (no 0)
  have cn (i : I) (c : Z B i = 0) (x : G) (h : B x = i) : x ≠ 26 := by
    intro e
    subst x
    rw [big,h,if_pos rfl] at c
    norm_num at c
  by_cases safe : Z B 1 = 0
  · have d := fixed B 1 2 1 (by decide) (by decide +kernel)
      (fun x k => (show ∀ t, t ≠ 26 → cost 1 t ≤ 1 by decide +kernel) x (cn 1 safe x k)) (no 2)
    have clear (D) (f : bad D 0 1) (l : c D 2 ≤ c B 2) : c B 0 < c D 0 :=
      lt_of_not_ge fun u => (b.2.1.2.1 D ((order B D 2).mpr l) ((iffBad D 0 1).mpr f)).not_ge
        ((order B D 0).mpr u)
    obtain ⟨⟨f,x,y⟩,⟨f',x',y'⟩,⟨f'',x'',y''⟩⟩ := wits
    have v0 := clear _ f
    have v1 := clear _ f'
    have v2 := clear _ f''
    cases g
    exfalso
    by_cases h10 : 10 ≤ c B 2
    · have con := v0 (by omega)
      omega
    by_cases h8 : 8 ≤ c B 2
    · have con := v1 (by omega)
      omega
    have con := v2 (by omega)
    omega
  have ed := ban B E b.1
  have ad := ban B A b.1
  have force : c B 2 = 10 ∧ q B 2 0 = 8 := by
    cases g
    have thin : c B 0 ≤ 170 := by
      by_contra! lt
      have dis := ed (by omega) (by omega) (by omega)
      omega
    have small := ad (by omega) (by omega) (by omega)
    constructor <;> omega
  refine ⟨(order B A 2).mpr (by omega),?_⟩
  by_contra n
  have d := fixed B 2 0 1 (by decide) (by decide +kernel) (by
    intro x hx
    by_contra! high
    have f : 1 < cost 2 x → 1 ≤ h x ∨ 1 ≤ MannaMany.g x :=
      (show ∀ d, 1 < cost 2 d → 1 ≤ h d ∨ 1 ≤ MannaMany.g d by decide +kernel) x
    have m : x ∈ allocation_bundle B 2 := by simp [allocation_bundle,hx]
    have low (d : G → ℤ) (u : ∀ x, 0 ≤ d x) : d x ≤ count B 2 d :=
      single_le_sum (fun y _ => u y) m
    have hx1 : h x ≤ H B 2 := low h (by decide +kernel)
    have hx2 : MannaMany.g x ≤ Z B 2 := low MannaMany.g (by decide +kernel)
    have q2 := (bill B 2).2.2
    have pos2 := pos B 2
    have w2 : q B 2 2 ≤ 10 := z.trans a2.le
    have := f high
    omega) n
  omega

end MannaMany

namespace MannaMany
open MannaBoundary MannaCycle MannaSplit MannaGuarantee MixedManna Finset

theorem signs : same v := by
  refine ⟨fun _ => false,?_⟩
  intro i t
  have h : 0 ≤ cost i t := (show ∀ i t, 0 ≤ cost i t by decide +kernel) i t
  simpa [v] using h

theorem nofree : ¬ ∃ D, ∀ i, 0 ≤ own v i D := by
  rintro ⟨B,w⟩
  have z (i : I) : c B i ≤ 0 := by
    simpa only [c,own,value_eq,neg_nonneg,Int.cast_nonpos] using w i
  have x0 := z 0
  have x1 := z 1
  have x2 := z 2
  have g := high B (x2.trans (by decide))
  cases g
  omega

end MannaMany
open MannaMany

theorem not_mixed_manna_minimax_ascent :
    ¬ (∀ m : ℕ, MannaGuarantee.ascent m) := by
  intro h
  have top (D) (p : MannaGuarantee.stage v D) : MannaBoundary.own v 2 D ≤ MannaBoundary.own v 2 A :=
    (le_total (MannaBoundary.own v 2 D) (MannaBoundary.own v 2 A)).elim id (fun r => (block D p r).1)
  obtain ⟨B,b,e,f⟩ := h 27 v signs nofree A startA top
  have bad := (block B b e.ge).2
  rcases f 2 0 with r|⟨x,m,r⟩
  · exact bad.1.not_ge r
  exact (bad.2 x m).not_ge r
