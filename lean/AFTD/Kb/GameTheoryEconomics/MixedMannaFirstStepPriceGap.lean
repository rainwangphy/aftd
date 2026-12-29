import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepGap
import AFTD.Kb.GameTheoryEconomics.MixedMannaCenterSafe
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepTop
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
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.MixedMannaPricePairBand
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare

/-!
# mixed_manna_first_step_price_gap

Topic: fair_division   Node: ebeeacdd0e93

Provenance: helper lemma. OP-13, IN-3265. No paired point case of mixed_manna_first_step_gap. Uses the price support at 00 and a second feasible pool from rotating the fixed bundles.

In a supported common-sign square with the given pattern and strict pivot signs let F consist of allocations improving the utility of 0 strictly from 00, keeping 1 at least at its utility at 11 and 2 at least at its utility at 00. Assume there is no efficient assignment in F satisfying both leaf EF1 comparisons. Then 2 fails toward 0 at 11 and 1 toward 2 at 01. Write X and Y for the bundles of 0 and 1 at 00, Z for that of 2 at 11, and x,y,z for their respective owner values. Put ℓ equal to 1's own utility at 11 and s equal to its value of Z. Then 2 values X less than its own bundle at 00, ℓ<s and z<x. There is an efficient maximizer E for 0 on F and E fails toward 1. No subset shared by the two pools Y union Z and the combined leaf bundles at E has agent-1 value in [ℓ,y+s−ℓ] or a total price in [z−s+ℓ,y+s−ℓ], where prices are the owners' bids at 00.
-/

namespace MannaHole
open MannaWindow MannaBoundary MannaCycle MannaSplit MixedManna MannaCrest MannaPayer Finset
variable {m : ℕ}
set_option maxHeartbeats 2000000

def pool (D : Assignment m) : Finset (Fin m) := univ.filter fun d => D d ≠ 2

theorem split (v : Profile m) (D : Assignment m) (i j : Fin 3)
    (ij : i ≠ j) (i2 : i ≠ 2) (j2 : j ≠ 2) (S : Finset (Fin m)) (s : S ⊆ pool D) :
    ∃ E, own v i E = ∑ d ∈ S, v i d ∧
      own v j E + (∑ d ∈ S, v j d) = ∑ d ∈ pool D, v j d ∧ own v 2 E = own v 2 D := by
  let E := fun d => if D d = 2 then (2 : Fin 3) else if d ∈ S then i else j
  have bi : allocation_bundle E i = S := by
    ext d
    by_cases h : d ∈ S
    · simp [allocation_bundle,E,h,(mem_filter.mp (s h)).2]
    by_cases r : D d = 2 <;> simp [allocation_bundle,E,h,r,i2.symm,ij.symm]
  have bj : allocation_bundle E j = pool D \ S := by
    ext d
    by_cases h : d ∈ S <;> by_cases r : D d = 2 <;>
      simp [allocation_bundle,E,pool,h,r,j2.symm,ij]
  have b2 : allocation_bundle E 2 = allocation_bundle D 2 := by
    ext d
    by_cases h : d ∈ S <;> by_cases r : D d = 2 <;> simp [allocation_bundle,E,r,h,i2,j2]
  exact ⟨E,by simp only [own,value,bi],by simp only [own,value,bj,sum_sdiff s],by simp only [own,value,b2]⟩

theorem poolSum (D : Assignment m) (w : Fin m → ℝ) :
    (∑ d ∈ pool D, w d) = (∑ d ∈ allocation_bundle D 0, w d) + ∑ d ∈ allocation_bundle D 1, w d := by
  have r : pool D = allocation_bundle D 0 ∪ allocation_bundle D 1 := by
    ext d
    simp only [pool,allocation_bundle,mem_filter,mem_union,mem_univ,true_and]
    generalize D d = i
    fin_cases i <;> decide
  rw [r,sum_union]
  apply disjoint_left.mpr
  intro d h k
  exact (by decide : (0:Fin 3) ≠ 1) ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)

def rot (A : Corners m) (c : Fin m) : Assignment m :=
  fun d => if d = c then 2 else Equiv.swap (0:Fin 3) 2 (A true true d)

theorem rotated (v : Profile m) (g c : Fin m) (A : Corners m) (h : cell v g c A) :
    own v 2 (rot A c) = MannaPayer.residual v g c A 2 0 + v 2 g + v 2 c ∧
    (∑ d ∈ pool (rot A c), v 1 d) = own v 1 (A false false) + value v (A true true) 1 2 ∧
    (∑ d ∈ pool (rot A c), v (A false false d) d) =
       own v 1 (A false false) + own v 2 (A true true) := by
  have b0 : allocation_bundle (rot A c) 0 = allocation_bundle (A true true) 2 := by
    ext d
    simp only [allocation_bundle,mem_filter,mem_univ,true_and]
    by_cases dc : d = c
    · simp [rot,dc,h.2.2.1]
    simp only [rot,dc,if_false]
    generalize A true true d = i
    fin_cases i <;> decide
  have b1 : allocation_bundle (rot A c) 1 = allocation_bundle (A false false) 1 := by
    ext d
    simp only [allocation_bundle,mem_filter,mem_univ,true_and]
    by_cases dc : d = c
    · simp [rot,dc,h.2.2.1]
    by_cases dg : d = g
    · simp [rot,dg,h.1,h.2.1]
    simp only [rot,dc,if_false,h.2.2.2.1 true true d dg dc]
    generalize A false false d = i
    fin_cases i <;> decide
  have b2 : allocation_bundle (rot A c) 2 = insert c (allocation_bundle (A true true) 0) := by
    ext d
    simp only [mem_insert,allocation_bundle,mem_filter,mem_univ,true_and]
    by_cases dc : d = c
    · simp [rot,dc]
    simp only [rot,dc,if_false,false_or]
    generalize A true true d = i
    fin_cases i <;> decide
  have e := restore v g c A h
  constructor
  · have z : c ∉ allocation_bundle (A true true) 0 := by simp [allocation_bundle,h.2.2.1]
    have val : own v 2 (rot A c) = v 2 c + value v (A true true) 2 0 := by simp [own,value,b2,z]
    rw [val,e]
    simp
    ring
  have p (a b) (i : Fin 3) :
      (∑ d ∈ allocation_bundle (A a b) i, v (A false false d) d) = own v i (A a b) := by
    apply sum_congr rfl
    intro d hd
    apply le_antisymm
    · simpa [(mem_filter.mp hd).2] using h.2.2.2.2 a b d (A false false d)
    exact h.2.2.2.2 false false d i
  rw [poolSum,poolSum,b0,b1,p,p]
  constructor
  · simp only [own,value]; ring
  exact add_comm _ _
theorem barrier (v : Profile m) (A : Corners m) (E R : Assignment m)
    (e : inside v A E) (f : fails v E 0 1)
    (max : ∀ D, inside v A D → own v 0 D ≤ own v 0 E)
    (r : own v 2 (A false false) ≤ own v 2 R)
    (S : Finset (Fin m)) (s : S ⊆ pool E ∩ pool R)
    (lo : own v 1 (A true true) ≤ ∑ d ∈ S, v 1 d)
    (hi : own v 1 (A true true) + (∑ d ∈ S, v 1 d) ≤ ∑ d ∈ pool R, v 1 d) :
    False := by
  have cap (D : Assignment m) (g : own v 0 E < own v 0 D)
      (k : own v 1 (A true true) ≤ own v 1 D) (l : own v 2 (A false false) ≤ own v 2 D) : False :=
    g.not_ge (max D ⟨e.1.trans g,k,l⟩)
  by_cases a : own v 0 E < ∑ d ∈ S, v 0 d
  · obtain ⟨D,d0,d1,d2⟩ := MannaHole.split v R 0 1 (by decide) (by decide) (by decide)
      S (s.trans inter_subset_right)
    exact cap D (a.trans_eq d0.symm) (by linarith only [d1,hi]) (d2.symm ▸ r)
  obtain ⟨D,d1,d0,d2⟩ := MannaHole.split v E 1 0 (by decide) (by decide) (by decide)
    S (s.trans inter_subset_left)
  refine cap D ?_ (d1.symm ▸ lo) (d2.symm ▸ e.2.2)
  rw [poolSum] at d0
  have z := f.1
  simp only [own,value] at d0 z a ⊢
  linarith

theorem situation (v : Profile m) (g c : Fin m) (A : Corners m)
    (h : cell v g c A) (pat : pattern v A)
    (ban : ∀ D, own v 2 (A false false) ≤ own v 2 D →
      own v 1 (A true true) ≤ own v 1 D → ¬ fails v D 1 0) :
    fails v (A true true) 2 0 ∧ fails v (A false true) 1 2 ∧
    value v (A false false) 2 0 < own v 2 (A false false) ∧
    own v 2 (A false false) ≤ own v 2 (rot A c) ∧
    own v 1 (A true true) < value v (A true true) 1 2 ∧
    own v 2 (A true true) < own v 0 (A false false) := by
  have eq := restore v g c A h
  rcases pat.2.2.2 with p|⟨p,q⟩|⟨p,q⟩
  · obtain ⟨W,w2,w1,f⟩ := MannaBand.reverseAt v _ (h.2.2.2.2 false false) pat.1
    refine (ban W w2.ge ?_ f).elim
    have k := (MannaPayer.compare _ _ _ _ h _ _ _ _ p).1
    simp only [own,w1,eq]
    simp at k ⊢
    exact k.le
  · obtain ⟨W,f,w1,w2⟩ := MannaCrest.flip v _ 1 2 0 (by decide) (by decide) (by decide) p
    refine (ban W ?_ w1.ge f).elim
    have k := (MannaPayer.compare _ _ _ _ h _ _ _ _ q).1
    rw [w2]
    simp [own,eq] at k ⊢
    linarith
  have x : value v (A false false) 2 0 ≤ own v 0 (A false false) := by
    apply sum_le_sum
    intro d hd
    simpa [(mem_filter.mp hd).2] using h.2.2.2.2 false false d 2
  have y := (MannaPayer.compare _ _ _ _ h _ _ _ _ p).1
  have z := (MannaPayer.compare _ _ _ _ h _ _ _ _ q).1
  refine ⟨p,q,?_,?_,?_,?_⟩
  · by_contra! k
    obtain ⟨W,f,w1,w2⟩ := MannaCrest.flip v _ 1 2 0 (by decide) (by decide) (by decide) q
    refine ban W ?_ ?_ f
    · rw [w2]
      simpa [own,eq] using k
    rw [w1]
    simp [own,eq]
  · rw [(rotated v g c A h).1]
    simp [own,eq] at y ⊢
    linarith
  · simp [own,eq] at z ⊢
    exact z
  simp [own,eq] at x y ⊢
  linarith

end MannaHole

open MannaWindow MannaBoundary MannaCycle MannaSplit MixedManna MannaCrest MannaHole Finset

theorem mixed_manna_first_step_price_gap (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (g c : Fin m) (A : Corners m) (hs : same v)
    (h : cell v g c A) (pg : 0 < v 2 g) (qc : v 2 c < 0) (pat : pattern v A)
    (none : ¬ ∃ D, paired v A D) :
    let x := own v 0 (A false false)
    let y := own v 1 (A false false)
    let z := own v 2 (A true true)
    let l := own v 1 (A true true)
    let s := value v (A true true) 1 2
    let p := fun d => v (A false false d) d
    fails v (A true true) 2 0 ∧ fails v (A false true) 1 2 ∧
    value v (A false false) 2 0 < own v 2 (A false false) ∧
    l < s ∧ z < x ∧
    ∃ E, efficient v E ∧ inside v A E ∧ fails v E 0 1 ∧
      (∀ D, inside v A D → own v 0 D ≤ own v 0 E) ∧
      (∀ S ⊆ pool E ∩ pool (rot A c),
        (∑ d ∈ S, v 1 d) < l ∨ y + s - l < ∑ d ∈ S, v 1 d) ∧
      (∀ S ⊆ pool E ∩ pool (rot A c),
        (∑ d ∈ S, p d) < z - s + l ∨ y + s - l < ∑ d ∈ S, p d) := by
  have no : ¬ MannaCrest.first v A := by
    rintro ⟨D,d,k,f⟩
    exact none ⟨D,d,k,fun r => (by decide : (1:Fin 3) ≠ 2) (f 0 1 r),
      fun r => (by decide : (0:Fin 3) ≠ 2) (f 1 0 r)⟩
  have dir := (mixed_manna_first_step_gap m v g c A hs h pg qc pat no).resolve_right (by
    rintro ⟨D,H,d,_⟩
    exact none ⟨D,d⟩)
  have lt (D) (q : own v 2 (A false false) ≤ own v 2 D) :
      own v 2 (A false false) - 1 < own v 2 D := by linarith
  obtain ⟨a,b,cost,r,ls,zx⟩ := situation v g c A h pat (fun D q => dir.2.2 D q (lt D q))
  obtain ⟨D,d,hi⟩ := chooseMax (inside v A) (own v 0) (MannaCrest.seed v g c A hs h pat)
  obtain ⟨E,e,u⟩ := improve v D
  have k : inside v A E := ⟨d.1.trans_le (u 0),d.2.1.trans (u 1),d.2.2.trans (u 2)⟩
  have max (W) (w : inside v A W) := (hi W w).trans (u 0)
  have f := dir.2.1 E e k (lt E k.2.2)
  intro x y z l s p
  have bar (S) (sb : S ⊆ pool E ∩ pool (rot A c)) :
      (∑ d ∈ S, v 1 d) < l ∨ y + s - l < ∑ d ∈ S, v 1 d := by
    by_contra! bad
    apply barrier v A E _ k f max r S sb bad.1
    rw [(rotated v g c A h).2.1]
    dsimp only [l,y,s] at bad
    linarith only [bad.2]
  refine ⟨a,b,cost,ls,zx,E,e,k,f,max,bar,?_⟩
  intro S sb
  have pp (d) : v 1 d ≤ p d := h.2.2.2.2 false false d 1
  rcases bar S sb with q|q
  · have t : (∑ d ∈ S, (p d - v 1 d)) ≤ ∑ d ∈ pool (rot A c), (p d - v 1 d) :=
      sum_le_sum_of_subset_of_nonneg (sb.trans inter_subset_right) (fun d _ _ => sub_nonneg.mpr (pp d))
    have P : (∑ d ∈ pool (rot A c), p d) = y + z := (rotated v g c A h).2.2
    have R : (∑ d ∈ pool (rot A c), v 1 d) = y + s := (rotated v g c A h).2.1
    rw [sum_sub_distrib,sum_sub_distrib,P,R] at t
    left
    linarith only [q,t]
  exact Or.inr (q.trans_le (sum_le_sum fun d _ => pp d))
