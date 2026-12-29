import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaLastPairedBarrier
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepTop
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowPayer
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# mixed_manna_priority_pair

Topic: fair_division   Node: a15df59b80a9

Provenance: helper lemma. IN-3298. Step toward ef1_po_mixed_manna_three_agents, OP-13, arXiv:1807.10684. Uses the opposite-failure crossing from mixed_manna_opposite_violations.

For m items and three additive real rows of common weak sign on each item, suppose rows 0 and 1 agree pointwise and their total on all items is strictly negative. Then there is an EF1, Pareto efficient assignment A that maximizes lexicographically the minimum and then the sum of the two identical agents' own utilities among all assignments giving agent 2 at least its utility in A. In particular A satisfies MannaPriority.Stable, including both comparisons toward 2.
-/

namespace MannaPriority
open MannaBoundary MannaCycle MannaSplit MixedManna Finset
variable {m : ℕ} {v : Profile m} {P : ℝ → Prop}
set_option maxHeartbeats 1500000

noncomputable def low (v : Profile m) (B : Assignment m) := min (own v 0 B) (own v 1 B)
noncomputable def pair (v : Profile m) (B : Assignment m) := own v 0 B + own v 1 B

structure Best (v : Profile m) (P : ℝ → Prop) (B : Assignment m) : Prop where
  mem : P (own v 2 B)
  first : ∀ D, P (own v 2 D) → low v D ≤ low v B
  second : ∀ D, P (own v 2 D) → low v B ≤ low v D → pair v D ≤ pair v B

theorem select (v : Profile m) (P : ℝ → Prop) (up : ∀ a b, P a → a ≤ b → P b)
    (ex : ∃ D, P (own v 2 D)) :
    ∃ B, Best v P B ∧ efficient v B := by
  obtain ⟨A,a,hi⟩ := chooseMax (fun D => P (own v 2 D)) (low v) ex
  obtain ⟨D,⟨d,k⟩,top⟩ := chooseMax (fun D => P (own v 2 D) ∧ low v A ≤ low v D)
    (pair v) ⟨A,a,le_rfl⟩
  obtain ⟨B,e,b⟩ := improve v D
  have l : low v D ≤ low v B := min_le_min (b 0) (b 1)
  exact ⟨B,⟨up _ _ d (b 2),fun C c => (hi C c).trans (k.trans l),
    fun C c z => (top C ⟨c,k.trans (l.trans z)⟩).trans (add_le_add (b 0) (b 1))⟩,e⟩

def flip (A : Assignment m) := Equiv.swap (0 : Fin 3) 1 ∘ A

theorem flips (eq : v 0 = v 1) (A : Assignment m) :
    own v 0 (flip A) = own v 1 A ∧ own v 1 (flip A) = own v 0 A ∧
    own v 2 (flip A) = own v 2 A ∧
    (fails v A 2 1 → fails v (flip A) 2 0) ∧
    (fails v A 1 2 → fails v (flip A) 0 2) ∧
    (fails v A 1 0 → fails v (flip A) 0 1) := by
  have b := bundle_relabel (Equiv.swap (0 : Fin 3) 1) A
  have x := b 0
  have y := b 1
  have z := b 2
  rw [Equiv.swap_apply_left] at x
  rw [Equiv.swap_apply_right] at y
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at z
  simp only [flip,own,fails,value,x,y,z,eq,imp_self,and_self]

theorem Best.flipBest {B : Assignment m} (b : Best v P B) (eq : v 0 = v 1) :
    Best v P (flip B) := by
  obtain ⟨x,y,z,_⟩ := flips eq B
  have l : low v (flip B) = low v B := by rw [low,low,x,y,min_comm]
  have t : pair v (flip B) = pair v B := by rw [pair,pair,x,y,add_comm]
  constructor
  · exact z.symm ▸ b.mem
  · rw [l]
    exact b.first
  rw [l,t]
  exact b.second

theorem Best.mutual {B : Assignment m} (b : Best v P B) (eq : v 0 = v 1) :
    ¬ fails v B 0 1 := by
  intro f
  obtain ⟨D,p,q,z,_⟩ := MannaThird.parts v 0 1 2 (by decide) (by decide) (by decide) B f
  have r : own v 0 B < own v 1 D := by simpa only [own,value,eq] using q
  exact (lt_min p r).not_ge ((b.first D (z.symm ▸ b.mem)).trans (min_le_left _ _))

theorem Best.excess {B : Assignment m} (b : Best v P B) (eq : v 0 = v 1)
    (neg : ∑ t, v 0 t < 0) (f : fails v B 0 2) :
    own v 1 B < value v B 0 2 := by
  have cmp := f.1
  by_contra! cap
  have h : value v B 0 1 = own v 1 B := by simp only [own,value,eq]
  have n : own v 0 B < 0 := by linarith only [MannaCrest.total v B 0,neg,h,cmp,cap]
  obtain ⟨d,hd,hd'⟩ : ∃ d ∈ allocation_bundle B 0, v 0 d < 0 := by
    by_contra! hx
    exact n.not_ge (sum_nonneg hx)
  have g := (mem_filter.mp hd).2
  have c := MannaPayer.eraseFail v B 0 2 f d
  rw [g,if_pos rfl,if_neg (by decide : (0:Fin 3) ≠ 2),sub_zero] at c
  let D := Function.update B d 1
  have p : own v 0 B < own v 0 D := by
    simp only [own,D,change_owner,mute_value,g]
    simp
    linarith only [hd']
  have q : own v 0 B < own v 1 D := by
    simp only [own,D,change_owner,mute_value,g]
    simp
    linarith only [c,cap,congrFun eq d]
  have z : own v 2 D = own v 2 B := by simp [own,D,change_owner,mute_value,g]
  exact (lt_min p q).not_ge ((b.first D (z.symm ▸ b.mem)).trans (min_le_left _ _))

end MannaPriority

namespace MannaPriority
open MannaBoundary MannaCycle MannaSplit MixedManna Finset
variable {m : ℕ} {v : Profile m} {A B : Assignment m}
set_option maxHeartbeats 1800000

theorem clash (hs : same v) (eq : v 0 = v 1) (neg : ∑ t, v 0 t < 0)
    (a : fails v A 2 0) (b : Best v (fun r => own v 2 A < r) B)
    (l : low v B ≤ low v A) (f : fails v B 0 2) : False := by
  have hi := b.excess eq neg f
  have l1 : low v B ≤ own v 1 A := l.trans (min_le_right _ _)
  obtain ⟨D,u,p,q⟩ := crossing v hs 2 0 1 (by decide) (by decide) (by decide) A B a f
  have d : low v B ≤ low v D :=
    le_min ((min_le_left _ _).trans p.le) ((le_min l1 (min_le_right _ _)).trans q)
  have gain : own v 1 D < own v 1 B := by
    have r := b.second D u d
    unfold pair at r
    linarith only [p,r]
  have ha : own v 1 A < own v 1 B :=
    lt_of_not_ge (fun ge => gain.not_ge ((le_min ge le_rfl).trans q))
  have lowA : own v 1 A ≤ own v 0 B := by
    by_contra! high
    exact (lt_min p ((lt_min high (high.trans ha)).trans_le q)).not_ge
      ((b.first D u).trans (min_le_left _ _))
  have back : own v 0 B ≤ own v 1 A := by
    rcases le_total (own v 0 B) (own v 1 B) with k|k
    · exact (min_eq_left k).symm.trans_le l1
    exact (ha.not_ge ((min_eq_right k).symm.trans_le l1)).elim
  have sameL := le_antisymm lowA back
  obtain ⟨W,w2,w0,w1,r⟩ := MannaThird.parts v 2 0 1 (by decide) (by decide) (by decide) A a
  have big : 2 * own v 1 B < value v W 0 0 + value v W 0 2 := by
    have pA : value v A 0 1 = own v 1 A := by simp only [own,value,eq]
    have pB : value v B 0 1 = own v 1 B := by simp only [own,value,eq]
    linarith only [MannaCrest.total v A 0,MannaCrest.total v B 0,pA,pB,sameL,r,hi]
  have use (C : Assignment m) (c : own v 2 A < own v 2 C) (j : own v 1 C = own v 1 A)
      (k : own v 1 B < own v 0 C) : False := by
    have z := b.second C c (le_min ((min_le_right _ _).trans k.le) (l1.trans j.ge))
    unfold pair at z
    linarith only [sameL,j,k,z]
  rcases lt_or_ge (own v 1 B) (value v W 0 0) with better|no
  · exact use W w2 w1 better
  let e := Equiv.swap (0 : Fin 3) 2
  have k2 : allocation_bundle (e ∘ W) 2 = allocation_bundle W 0 := by
    simpa only [e,Equiv.swap_apply_left] using bundle_relabel e W 0
  have k1 : allocation_bundle (e ∘ W) 1 = allocation_bundle W 1 := by
    simpa only [e,Equiv.swap_apply_of_ne_of_ne (by decide : (1:Fin 3) ≠ 0)
      (by decide : (1:Fin 3) ≠ 2)] using bundle_relabel e W 1
  have k0 : allocation_bundle (e ∘ W) 0 = allocation_bundle W 2 := by
    simpa only [e,Equiv.swap_apply_right] using bundle_relabel e W 2
  have better : own v 1 B < value v W 0 2 := by linarith only [big,no]
  exact use (e ∘ W) (by simpa only [own,value,k2] using w0)
    (by simpa only [own,value,k1] using w1) (by simpa only [own,value,k0] using better)

end MannaPriority

namespace MannaPriority
open MannaBoundary MannaCycle MannaSplit MixedManna Finset
variable {m : ℕ} {v : Profile m} {A B : Assignment m}

theorem advance (hs : same v) (eq : v 0 = v 1) (neg : ∑ t, v 0 t < 0)
    (a : fails v A 2 0 ∨ fails v A 2 1) (b : Best v (fun r => own v 2 A < r) B)
    (l : low v B ≤ low v A) : ¬ fails v B 0 2 ∧ ¬ fails v B 1 2 := by
  have r (X : Assignment m) (f : fails v X 2 0) (c : own v 2 X = own v 2 A)
      (le : low v X = low v A) : ¬ fails v B 0 2 ∧ ¬ fails v B 1 2 := by
    obtain ⟨x,y,_,_,e,_⟩ := flips eq B
    have top : Best v (fun r => own v 2 X < r) B := by rw [c]; exact b
    have up : low v (flip B) = low v B := by rw [low,low,x,y,min_comm]
    exact ⟨clash hs eq neg f top (l.trans le.ge),fun g =>
      clash hs eq neg f (top.flipBest eq) (up.trans_le (l.trans le.ge)) (e g)⟩
  rcases a with a|a
  · exact r A a rfl rfl
  obtain ⟨x,y,z,e,_⟩ := flips eq A
  exact r (flip A) (e a) z (by rw [low,low,x,y,min_comm])

def Stable (v : Profile m) (A : Assignment m) : Prop :=
  efficient v A ∧ Best v (fun t => own v 2 A ≤ t) A ∧ ¬ fails v A 0 2 ∧ ¬ fails v A 1 2

theorem restrictBest {P : ℝ → Prop} (b : Best v P B) (up : ∀ a t, P a → a ≤ t → P t) :
    Best v (fun t => own v 2 B ≤ t) B :=
  ⟨le_rfl,fun D d => b.first D (up _ _ b.mem d),fun D d => b.second D (up _ _ b.mem d)⟩

theorem start (eq : v 0 = v 1) (neg : ∑ t, v 0 t < 0) : ∃ A, Stable v A := by
  obtain ⟨A,b,h⟩ := MannaPriority.select v (fun _ => True) (by simp) ⟨fun _ => 2,trivial⟩
  have l : 0 ≤ low v A := by
    have q := b.first (fun _ => 2) trivial
    simpa [own,low,value,allocation_bundle] using q
  have no (D : Assignment m) (d : Best v (fun _ => True) D) (z : 0 ≤ low v D)
      (f : fails v D 0 2) : False := by
    have h1 : value v D 0 1 = own v 1 D := by simp only [own,value,eq]
    have t := d.excess eq neg f
    obtain ⟨z0,z1⟩ := le_min_iff.mp z
    linarith only [z0,z1,MannaCrest.total v D 0,h1,neg,t]
  obtain ⟨x,y,_,_,e,_⟩ := flips eq A
  have lf : low v (flip A) = low v A := by rw [low,low,x,y,min_comm]
  exact ⟨A,h,restrictBest b (by simp),no A b l,fun g =>
    no (flip A) (b.flipBest eq) (l.trans lf.ge) (e g)⟩

theorem step (hs : same v) (eq : v 0 = v 1) (neg : ∑ t, v 0 t < 0)
    (a : Stable v A) (f : fails v A 2 0 ∨ fails v A 2 1) :
    ∃ B, Stable v B ∧ own v 2 A < own v 2 B := by
  have ex : ∃ D, own v 2 A < own v 2 D := by
    rcases f with h|h
    · obtain ⟨D,d,_⟩ := MannaThird.parts v 2 0 1 (by decide) (by decide) (by decide) A h
      exact ⟨D,d⟩
    obtain ⟨D,d,_⟩ := MannaThird.parts v 2 1 0 (by decide) (by decide) (by decide) A h
    exact ⟨D,d⟩
  have up (s t) (u : own v 2 A < s) (w : s ≤ t) := u.trans_le w
  obtain ⟨B,b,h⟩ := MannaPriority.select v (fun t => own v 2 A < t) up ex
  have k : own v 2 A < own v 2 B := b.mem
  exact ⟨B,⟨h,restrictBest b up,advance hs eq neg f b (a.2.1.first B k.le)⟩,k⟩

end MannaPriority

open MannaPriority MannaBoundary MannaCycle MannaSplit MixedManna

theorem mixed_manna_priority_pair (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (hs : MannaCycle.same v) (eq : v 0 = v 1) (neg : ∑ t, v 0 t < 0) :
    ∃ A, MixedManna.fair v A ∧ MannaPriority.Stable v A := by
  obtain ⟨A,a,top⟩ := chooseMax (Stable v) (own v 2) (start eq neg)
  have no (f : fails v A 2 0 ∨ fails v A 2 1) : False := by
    obtain ⟨B,b,k⟩ := step hs eq neg a f
    exact k.not_ge (top B b)
  have n10 : ¬ fails v A 1 0 := fun h =>
    (a.2.1.flipBest eq).mutual eq ((flips eq A).2.2.2.2.2 h)
  have n01 := a.2.1.mutual eq
  refine ⟨A,?_,a⟩
  intro i j
  by_contra! bad
  have h : fails v A i j := bad
  have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ h.1
  fin_cases i <;> fin_cases j <;>
    first | exact ne rfl | exact n10 h | exact n01 h | exact a.2.2.1 h | exact a.2.2.2 h |
      exact no (.inl h) | exact no (.inr h)
