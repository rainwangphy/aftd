import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaNegativeCycleObstruction
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C

/-!
# mixed_manna_strict_cycle_box

Topic: fair_division   Node: 22cbbc940f61

Provenance: original. Related work: OP-13, arXiv:1807.10684. After mixed_manna_negative_cycle_obstruction, strict slack test in 83339 and 84396.

There are three additive real rows on ten items with weak common signs, each item nonnegative for all or nonpositive for all. An ordered failure means strict envy persisting after every single deletion from the two bundles. For any assignment with a failure, some agent other than its target has utility at most −8. Exactly three assignments give all agents at least −8. All three are Pareto efficient. They have respectively failures 0 to 1, 1 to 2 and 2 to 0 with utility −8 for the source, −7 for the target and −6 for the third agent each time. No assignment makes all three strictly exceed −8.
-/

namespace MannaOpenFace
open Finset MixedManna MannaSplit MannaBoundary MannaCycle
open MannaNegative (a b c want q I G Alloc three third)
def cost : I → G → ℤ :=
  ![![3,4,4,50,50,50,7,10,10,0],
    ![7,10,10,3,4,4,50,50,50,0],
    ![50,50,50,7,10,10,3,4,4,0]]
def u (i : I) (x : G) : ℤ := (if x = 9 then 32 else 0) - cost i x
def z (A : Alloc) (i j : I) : ℤ := ∑ x ∈ allocation_bundle A j, u i x
def bill (A : Alloc) (i j : I) : ℤ := ∑ x ∈ allocation_bundle A j, cost i x
def bad (A : Alloc) (i j : I) : Prop :=
  z A i i < z A i j ∧
    ∀ x ∈ allocation_bundle A i ∪ allocation_bundle A j,
      (∑ y ∈ (allocation_bundle A i).erase x, u i y) <
       ∑ y ∈ (allocation_bundle A j).erase x, u i y
noncomputable def v (i : I) (x : G) : ℝ := u i x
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


set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

theorem old (A : Alloc) (i : I) (h : -8 ≤ z A i i) : -8 ≤ MannaNegative.z A i i := by
  let S := allocation_bundle A i
  have out : S ⊆ univ \ F i := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun he => excludeF A i h x he (mem_filter.mp hx).2⟩
  rw [MannaNegative.account]
  by_cases good : A 9 = i
  · have cap : ∀ j, ∑ x ∈ univ \ F j, MannaNegative.cost j x ≤ 40 := by decide +kernel
    have b : MannaNegative.bill A i i ≤ 40 :=
      (sum_le_sum_of_subset_of_nonneg out (fun x _ _ => MannaNegative.nonneg i x)).trans (cap i)
    rw [if_pos good]
    omega
  rw [account,if_neg good] at h
  rw [if_neg good]
  by_cases diff : ∃ x ∈ S, cost i x ≠ MannaNegative.cost i x
  · obtain ⟨x,hx,hc⟩ := diff
    have big : ∀ j y, cost j y ≠ MannaNegative.cost j y →
        cost j y = 7 ∧ MannaNegative.cost j y = 8 := by decide +kernel
    obtain ⟨cx,dx⟩ := big i x hc
    have ss : S = {x} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨hx,?_⟩
      intro y hy
      by_contra ne
      have sub : ({y,x} : Finset G) ⊆ S := by simp [insert_subset_iff,hx,hy]
      have cmp : ∑ l ∈ ({y,x} : Finset G), cost i l ≤ bill A i i :=
        sum_le_sum_of_subset_of_nonneg sub fun l _ _ => nonneg i l
      rw [Finset.sum_pair ne,cx] at cmp
      have low : ∀ j l, l ≠ 9 → 3 ≤ cost j l := by decide +kernel
      have yn : y ≠ 9 := by
        intro ey
        apply good
        rw [← ey]
        exact (mem_filter.mp hy).2
      have := low i y yn
      omega
    change -8 ≤ 0 - ∑ l ∈ S, MannaNegative.cost i l
    rw [ss,sum_singleton,dx]
    decide
  push Not at diff
  have eq : bill A i i = MannaNegative.bill A i i := sum_congr rfl diff
  rw [← eq]
  exact h

theorem exact_box (A : Alloc) (h : ∀ i, -8 ≤ z A i i) : A = want (A 9) :=
  MannaNegative.exact_box A fun i => old A i (h i)
theorem row (k : I) :
    (∀ i, -8 ≤ z (want k) i i) ∧ (∑ i, z (want k) i i) = -21 := by
  revert k
  decide +kernel
theorem total (A : Alloc) (low : ∀ i, -8 ≤ z A i i) : (∑ i, z A i i) = -21 := by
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
theorem signs : same v := by
  refine ⟨fun x => decide (x = 9),?_⟩
  intro i x
  by_cases h : x = 9
  · subst x
    have hp : ∀ i, 0 ≤ u i 9 := by decide +kernel
    simpa [v] using (show (0:ℝ) ≤ u i 9 by exact_mod_cast hp i)
  have neg : u i x ≤ 0 := by simpa [u,h] using neg_nonpos.mpr (nonneg i x)
  simpa [v,h] using (show (u i x : ℝ) ≤ 0 by exact_mod_cast neg)


theorem cycle :
    (fails v a 0 1 ∧ own v 0 a = -8 ∧ own v 1 a = -7 ∧ own v 2 a = -6) ∧
    (fails v b 1 2 ∧ own v 1 b = -8 ∧ own v 2 b = -7 ∧ own v 0 b = -6) ∧
    (fails v c 2 0 ∧ own v 2 c = -8 ∧ own v 0 c = -7 ∧ own v 1 c = -6) := by
  simp only [← vf,own,castZ]
  norm_cast
theorem inside (k : I) : ∀ i, q i ≤ own v i (want k) := by
  intro i
  rw [own,castZ,q]
  exact_mod_cast (row k).1 i

end MannaOpenFace

open MannaOpenFace MannaCycle MannaBoundary MixedManna
open MannaNegative (a b c q)

theorem mixed_manna_strict_cycle_box :
    ∃ (w : Fin 3 → Fin 10 → ℝ) (A B C : Fin 10 → Fin 3),
      MannaCycle.same w ∧ MannaCycle.quiet w (fun _ => -8) ∧
      (MannaSplit.fails w A 0 1 ∧ MannaBoundary.own w 0 A = -8 ∧
        MannaBoundary.own w 1 A = -7 ∧ MannaBoundary.own w 2 A = -6) ∧
      (MannaSplit.fails w B 1 2 ∧ MannaBoundary.own w 1 B = -8 ∧
        MannaBoundary.own w 2 B = -7 ∧ MannaBoundary.own w 0 B = -6) ∧
      (MannaSplit.fails w C 2 0 ∧ MannaBoundary.own w 2 C = -8 ∧
        MannaBoundary.own w 0 C = -7 ∧ MannaBoundary.own w 1 C = -6) ∧
      MixedManna.efficient w A ∧ MixedManna.efficient w B ∧ MixedManna.efficient w C ∧
      (∀ X, (∀ i, -8 ≤ MannaBoundary.own w i X) ↔ (X = A ∨ X = B ∨ X = C)) ∧
      ¬ ∃ Y, ∀ i, -8 < MannaBoundary.own w i Y := by
  refine ⟨v,a,b,c,signs,still,cycle.1,cycle.2.1,cycle.2.2,all_po 2,all_po 0,all_po 1,?_,?_⟩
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
  rintro ⟨Y,h⟩
  have e := exact_box Y (feasible Y (fun i => (h i).le))
  generalize Y 9 = k at e
  rw [e] at h
  fin_cases k
  · exact (ne_of_gt (h 1)) cycle.2.1.2.1
  · exact (ne_of_gt (h 2)) cycle.2.2.2.1
  exact (ne_of_gt (h 0)) cycle.1.2.1
