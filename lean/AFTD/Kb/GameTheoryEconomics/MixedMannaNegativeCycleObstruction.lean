import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mixed_manna_negative_cycle_obstruction

Topic: fair_division   Node: 5a26b40c8a8e

Provenance: original. Related work: OP-13, arXiv:1807.10684. Experiment 82731. Tests whether the cyclic escape in ef1_po_mixed_manna_three_of_cyclic_escape follows for a feasible negative joint boundary with efficient failure witnesses. This only concerns an intermediate property.

There are three additive real utility rows on ten indivisible items, three thresholds all equal to −8 and complete assignments A, B, C with the following properties. On each item the signs are weakly common, so either all utilities are nonnegative or all are nonpositive. A failure from i toward j means that i strictly envies j even after any single deletion from either of their bundles. In every assignment with any failure at least one agent other than the target is at or below threshold. No assignment strictly beats all three thresholds. In A, B, C respectively there are failures 0 to 1, 1 to 2 and 2 to 0 with source and outside agent meeting threshold and the outside agent strictly above threshold. The three assignments are Pareto efficient. An assignment meets all three thresholds if and only if it equals A, B or C. There is no escape at these thresholds and no allocation with all three utilities nonnegative. Here an escape is an assignment X and an agent k meeting threshold with both other agents strictly above threshold, such that in any failure with k meeting threshold, if k is the source then the outside agent gets strictly less than in X, while for any failure between the other two agents the source gets strictly less than in X.
-/

namespace MannaNegative
open Finset MixedManna MannaSplit MannaBoundary MannaCycle
abbrev I := Fin 3
abbrev G := Fin 10
abbrev Alloc := G → I
def cost : I → G → ℤ :=
  ![![3,4,4,50,50,50,8,10,10,0],
    ![8,10,10,3,4,4,50,50,50,0],
    ![50,50,50,8,10,10,3,4,4,0]]
def u (i : I) (x : G) : ℤ := (if x = 9 then 32 else 0) - cost i x
def a : Alloc := ![1,0,0,2,2,2,2,2,2,2]
def b : Alloc := ![0,0,0,2,1,1,0,0,0,0]
def c : Alloc := ![1,1,1,1,1,1,0,2,2,1]
def z (A : Alloc) (i j : I) : ℤ := ∑ x ∈ allocation_bundle A j, u i x
def bill (A : Alloc) (i j : I) : ℤ := ∑ x ∈ allocation_bundle A j, cost i x
def bad (A : Alloc) (i j : I) : Prop :=
  z A i i < z A i j ∧
    ∀ x ∈ allocation_bundle A i ∪ allocation_bundle A j,
      (∑ y ∈ (allocation_bundle A i).erase x, u i y) <
       ∑ y ∈ (allocation_bundle A j).erase x, u i y
noncomputable def v (i : I) (x : G) : ℝ := u i x
noncomputable def q : Levels := fun _ => -8

theorem castZ (A : Alloc) (i j : I) : value v A i j = (z A i j : ℝ) := by
  simp only [v,value,z,Int.cast_sum]
theorem vf (X : Alloc) (i j : I) : bad X i j ↔ fails v X i j := by
  simp only [bad,z,fails,value,v,← Int.cast_sum,Int.cast_lt]
theorem account (A : Alloc) (i j : I) : z A i j =
    (if A 9 = j then 32 else 0) - bill A i j := by
  simp [z,u,bill,sum_sub_distrib,allocation_bundle]
theorem nonneg : ∀ i x, 0 ≤ cost i x := by decide +kernel
theorem pos : ∀ i x, x ≠ 9 → 0 < cost i x := by decide +kernel
theorem paid (A : Alloc) (i : I) (x : G) : cost i x ≤ bill A i (A x) :=
  single_le_sum (f := cost i) (fun y _ => nonneg i y) (by simp [allocation_bundle])

def F (k : I) := univ.filter fun x => cost k x = 50
theorem heavy : ∀ (k i : I), 11 ≤ ∑ x ∈ F k, cost i x := by decide +kernel
theorem excludeF (A : Alloc) (k : I) (h : -8 ≤ z A k k) :
    ∀ x ∈ F k, A x ≠ k := by
  intro x hx eq
  have p := paid A k x
  rw [eq,(mem_filter.mp hx).2] at p
  rw [account] at h
  split at h <;> omega

def tiny : I → G := ![0,3,6]
theorem large (A : Alloc) (i : I) (h : 3 < bill A i i) :
    ∃ x ∈ allocation_bundle A i, 4 ≤ cost i x := by
  by_contra! no
  have sm : ∀ s x, cost s x < 4 → cost s x ≤ if x = tiny s then 3 else 0 := by
    decide +kernel
  have b : bill A i i ≤ ∑ x ∈ allocation_bundle A i, (if x = tiny i then 3 else 0 : ℤ) :=
    sum_le_sum fun x hx => sm _ _ (no x hx)
  simp only [sum_ite_eq'] at b
  split at b <;> omega

theorem three : ∀ s t k x : I, s ≠ t → t ≠ k → k ≠ s → x ≠ k → x = s ∨ x = t := by
  decide +kernel
theorem third : ∀ s t : I, s ≠ t → ∃ k : I, t ≠ k ∧ k ≠ s := by
  decide +kernel
theorem repair (A : Alloc) (s t k : I) (st : s ≠ t) (tk : t ≠ k) (ks : k ≠ s)
    (hk : A 9 = k) (cs : -8 < z A s s) (ck : -8 < z A k k) (f : bad A s t) :
    False := by
  have r := excludeF A k ck.le
  have cover : F k ⊆ allocation_bundle A s ∪ allocation_bundle A t := by
    intro x hx
    have ne := r x hx
    have : A x = s ∨ A x = t := three s t k (A x) st tk ks ne
    simpa [allocation_bundle] using this
  have dis : Disjoint (allocation_bundle A s) (allocation_bundle A t) := by
    apply disjoint_left.mpr
    exact fun _ x y => st ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2)
  have b : 11 ≤ bill A s s + bill A s t := by
    unfold bill
    rw [← sum_union dis]
    exact (heavy k s).trans (sum_le_sum_of_subset_of_nonneg cover (fun x _ _ => nonneg s x))
  have lt := f.1
  rw [account,hk,if_neg ks] at cs
  rw [account,account,hk,if_neg ks,if_neg tk.symm] at lt
  obtain ⟨x,hx,hc⟩ := large A s (by omega)
  have nx : x ≠ 9 := by
    intro e
    have a := (mem_filter.mp hx).2
    rw [e,hk] at a
    exact ks a
  have ne : x ∉ allocation_bundle A t := disjoint_left.mp dis hx
  have del := f.2 x (mem_union_left _ hx)
  rw [erase_eq_of_notMem ne] at del
  have id : (∑ y ∈ (allocation_bundle A s).erase x, u s y) + u s x = z A s s :=
    sum_erase_add _ _ hx
  change (∑ y ∈ (allocation_bundle A s).erase x, u s y) < z A s t at del
  rw [account,hk,if_neg tk.symm] at del
  rw [account,hk,if_neg ks,show u s x = 0 - cost s x by simp [u,nx]] at id
  omega

theorem still : quiet v q := by
  intro A s t f h
  have st : s ≠ t := by rintro rfl; exact lt_irrefl _ f.1
  obtain ⟨k,tk,ks⟩ := third s t st
  have low (i : I) (ne : i ≠ t) : -8 < z A i i := by
    have hh := h i ne
    rw [own,castZ,q] at hh
    exact_mod_cast hh
  have cs := low s st
  have ck := low k tk.symm
  have ff := (vf A s t).mpr f
  by_cases hk : A 9 = k
  · exact repair A s t k st tk ks hk cs ck ff
  have r := excludeF A s cs.le
  rw [account,if_neg hk] at ck
  obtain ⟨x,hx,xt⟩ : ∃ x ∈ F s, A x = t := by
    by_contra! no
    have cover : F s ⊆ allocation_bundle A k := by
      intro x hx
      have ne := r x hx
      have nt := no x hx
      have : A x = k := (three t k s (A x) tk ks st ne).resolve_left nt
      simp [allocation_bundle,this]
    have b : 11 ≤ bill A k k :=
      (heavy s k).trans (sum_le_sum_of_subset_of_nonneg cover (fun y _ _ => nonneg k y))
    omega
  have b := paid A s x
  rw [xt,(mem_filter.mp hx).2] at b
  have lt := ff.1
  rw [account A s t] at lt
  split at lt <;> omega

def first : I → G := ![3,6,0]
def middle : I → G := ![4,7,1]
def last : I → G := ![5,8,2]
def want : I → Alloc := ![b,c,a]
def part (k : I) (A : Alloc) (i : I) := (F k).filter (fun x => A x = i)
def slice (k x y w : I) (l : G) : I :=
  if l = first k then x else if l = middle k then y else w

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

theorem table : ∀ k x y w : I, x ≠ k → y ≠ k → w ≠ k →
    (∀ i, i ≠ k → (∑ g ∈ part k (slice k x y w) i, cost i g) ≤ 8) →
    (∀ i, i ≠ k → (∑ g ∈ part k (slice k x y w) i, cost i g) = 8) ∧
    (∀ g ∈ F k, slice k x y w g = want k g) := by
  decide +kernel

theorem exact_box (A : Alloc) (low : ∀ i, -8 ≤ z A i i) : A = want (A 9) := by
  let k := A 9
  have small (i : I) (ne : i ≠ k) : bill A i i ≤ 8 := by
    have h := low i
    rw [account,if_neg ne.symm] at h
    omega
  have inc (i : I) : part k A i ⊆ allocation_bundle A i :=
    fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  have ub (i : I) : (∑ g ∈ part k A i, cost i g) ≤ bill A i i :=
    sum_le_sum_of_subset_of_nonneg (inc i) (fun x _ _ => nonneg i x)
  have facts : ∀ j : I, first j ∈ F j ∧ middle j ∈ F j ∧ last j ∈ F j ∧
      ∀ g ∈ F j, g = first j ∨ g = middle j ∨ g = last j := by decide +kernel
  let P := slice k (A (first k)) (A (middle k)) (A (last k))
  have agree (g) (hg : g ∈ F k) : P g = A g := by
    unfold P slice
    split
    · next e => rw [e]
    split
    · next e => rw [e]
    next d e =>
      have h := (facts k).2.2.2 g hg
      rw [(h.resolve_left d).resolve_left e]
  have eq (i : I) : part k P i = part k A i := by
    ext g
    simp only [part,mem_filter]
    by_cases hg : g ∈ F k
    · rw [agree g hg]
    simp [hg]
  have cap (i : I) (ne : i ≠ k) : (∑ g ∈ part k P i, cost i g) ≤ 8 := by
    rw [eq]
    exact (ub i).trans (small i ne)
  have r := excludeF A k (low k)
  obtain ⟨tot,matchF⟩ := table k _ _ _ (r _ (facts k).1) (r _ (facts k).2.1)
    (r _ (facts k).2.2.1) cap
  have full (i : I) (ne : i ≠ k) : (∑ g ∈ part k A i, cost i g) = 8 := by
    rw [← eq]
    exact tot i ne
  funext g
  change A g = want k g
  by_cases hg : g ∈ F k
  · exact (agree g hg).symm.trans (matchF _ hg)
  have elsewhere : ∀ i x, x ∉ F i → want i x = i := by decide +kernel
  rw [elsewhere k g hg]
  by_contra ne
  have hn : g ≠ 9 := by rintro rfl; exact ne rfl
  have hmem : g ∉ part k A (A g) := fun t => hg (mem_filter.mp t).1
  have sub : insert g (part k A (A g)) ⊆ allocation_bundle A (A g) :=
    insert_subset (by simp [allocation_bundle]) (inc (A g))
  have p : (∑ x ∈ insert g (part k A (A g)), cost (A g) x) ≤ bill A (A g) (A g) :=
    sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => nonneg _ _)
  rw [sum_insert hmem,full (A g) ne] at p
  have enough := small _ ne
  have := pos (A g) g hn
  omega

theorem row (k : I) :
    (∀ i, -8 ≤ z (want k) i i) ∧ (∑ i, z (want k) i i) = -23 := by
  revert k
  decide +kernel
theorem total (A : Alloc) (low : ∀ i, -8 ≤ z A i i) : (∑ i, z A i i) = -23 := by
  rw [exact_box A low]
  exact (row _).2
theorem all_po (k : I) : efficient v (want k) := by
  rintro ⟨B,ge,i,gt⟩
  simp only [castZ,Int.cast_le,Int.cast_lt] at ge gt
  have hB (j) := ((row k).1 j).trans (ge j)
  have lt := sum_lt_sum (s := univ) (f := fun j => z (want k) j j) (g := fun j => z B j j)
    (fun j _ => ge j) ⟨i,mem_univ _,gt⟩
  rw [(row k).2,total B hB] at lt
  exact lt_irrefl _ lt
theorem feasible (A : Alloc) (h : ∀ i, q i ≤ own v i A) :
    ∀ i, -8 ≤ z A i i := by
  intro i
  have hi := h i
  rw [own,castZ,q] at hi
  exact_mod_cast hi
theorem noTwo (A : Alloc) (h : ∀ i, q i ≤ own v i A) (k : I)
    (hi : ∀ i, i ≠ k → q i < own v i A) : False := by
  have low := feasible A h
  have gt (i : I) (ne : i ≠ k) : -8 < z A i i := by
    have b := hi i ne
    rw [own,castZ,q] at b
    exact_mod_cast b
  have s := total A low
  have counts : ∀ j : I, (∑ i : I, if i = j then (-8:ℤ) else -7) = -22 := by decide +kernel
  have bound : (∑ i : I, if i = k then (-8:ℤ) else -7) ≤ ∑ i, z A i i := by
    apply sum_le_sum
    intro i _
    by_cases h : i = k
    · rw [if_pos h]
      exact low i
    rw [if_neg h]
    have := gt i h
    omega
  rw [counts,s] at bound
  omega

theorem signs : same v := by
  refine ⟨fun x => decide (x = 9),?_⟩
  intro i x
  by_cases h : x = 9
  · subst x
    have hp : ∀ i, 0 ≤ u i 9 := by decide +kernel
    simpa [v] using (show (0:ℝ) ≤ u i 9 by exact_mod_cast hp i)
  have neg : u i x ≤ 0 := by simpa [u,h] using neg_nonpos.mpr (nonneg i x)
  simpa [v,h] using (show (u i x : ℝ) ≤ 0 by exact_mod_cast neg)

theorem cycle : (active v q 0 1 2 a ∧ q 2 < own v 2 a) ∧
    (active v q 1 2 0 b ∧ q 0 < own v 0 b) ∧
    (active v q 2 0 1 c ∧ q 1 < own v 1 c) := by
  simp only [active,← vf,own,castZ,q]
  norm_cast

theorem inside (k : I) : ∀ i, q i ≤ own v i (want k) := by
  intro i
  rw [own,castZ,q]
  exact_mod_cast (row k).1 i
end MannaNegative

open MannaNegative MannaCycle MannaBoundary MixedManna

theorem mixed_manna_negative_cycle_obstruction :
    ∃ (w : Fin 3 → Fin 10 → ℝ) (p : Fin 3 → ℝ) (A B C : Fin 10 → Fin 3),
      (∀ i, p i = -8) ∧ MannaCycle.same w ∧ MannaCycle.quiet w p ∧
      MannaCycle.closedAt w p ∧
      (MannaCycle.active w p 0 1 2 A ∧ p 2 < MannaBoundary.own w 2 A) ∧
      (MannaCycle.active w p 1 2 0 B ∧ p 0 < MannaBoundary.own w 0 B) ∧
      (MannaCycle.active w p 2 0 1 C ∧ p 1 < MannaBoundary.own w 1 C) ∧
      MixedManna.efficient w A ∧ MixedManna.efficient w B ∧ MixedManna.efficient w C ∧
      (∀ X, (∀ i, p i ≤ MannaBoundary.own w i X) ↔ (X = A ∨ X = B ∨ X = C)) ∧
      ¬ MannaBoundary.exitAt w p ∧ ¬ ∃ Y, ∀ i, 0 ≤ MannaBoundary.own w i Y := by
  have cl : closedAt v q := by
    rintro ⟨D,d⟩
    exact noTwo D (fun i => (d i).le) 0 (fun i _ => d i)
  refine ⟨v,q,a,b,c,fun i => rfl,signs,still,cl,cycle.1,cycle.2.1,cycle.2.2,
    all_po 2,all_po 0,all_po 1,?_,?_,?_⟩
  · intro X
    constructor
    · intro h
      have e := exact_box X (feasible X h)
      generalize X 9 = k at e
      fin_cases k
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      exact Or.inl e
    rintro (rfl|rfl|rfl)
    · exact inside 2
    · exact inside 0
    exact inside 1
  · rintro ⟨k,B,hk,hi,_⟩
    exact noTwo B (fun i => by
      by_cases e : i = k
      · exact e.symm ▸ hk
      exact (hi i e).le) k hi
  rintro ⟨Y,h⟩
  exact cl ⟨Y,fun i => lt_of_lt_of_le (show q i < 0 by unfold q; norm_num) (h i)⟩
