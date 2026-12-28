import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowPayer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPricePairBand
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaEf1PairAtEveryFloor
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative

/-!
# mixed_manna_price_window_small_items

Topic: fair_division   Node: ac94fd6a501f

Provenance: helper lemma. OP-13, arXiv:1807.10684. Individual-item sufficient condition for mixed_manna_price_window. Uses mixed_manna_price_pair_band. Experiment 85335 contrasts it with varying just one weight.

Consider three additive rows with weakly common signs and four maximizing assignments where g goes to 0 or 2 by the first bit, c to 1 or 2 by the second bit, and all other owners stay fixed. At 00 both pivots belong to 2 and 0 envies 1 after every single deletion. Let X,Y be the bundles of 0 and 1 at 00. Suppose that in each row i = 0,1 every bundle containing c has value at most Hᵢ. Require either Hᵢ ≤ vᵢ(X), or 2Hᵢ + 3Lᵢ ≤ vᵢ(X)+vᵢ(Y), where Lᵢ bounds every absolute bid of row i on X and Y. Every bundle containing c without g must be strictly worse for 2 than its own at 00. Then a complete EF1 Pareto-efficient assignment meets the own utility floors for 0 at 00, 1 at 11 and 2 at 10.
-/

set_option maxHeartbeats 1700000
namespace MannaThreshold
open Finset MixedManna MannaSplit MannaWindow
variable {m : ℕ}
abbrev V (m : ℕ) := Fin 3 → Fin m → ℝ

theorem totals (v : V m) (A B : Assignment m) (i j : Fin 3)
    (ij : i ≠ j) (hi : i ≠ 2) (hj : j ≠ 2)
    (same : ∀ t, B t = 2 ↔ A t = 2) :
    value v B i i + value v B i j = value v A i 0 + value v A i 1 := by
  have eq (D : Assignment m) :
      value v D i 0 + value v D i 1 + value v D i 2 = ∑ t, v i t := by
    rw [← Fin.sum_univ_three (value v D i)]
    simp only [value,allocation_bundle,sum_filter]
    rw [sum_comm]; simp
  have e : allocation_bundle B 2 = allocation_bundle A 2 := by
    ext t; simp [allocation_bundle,same]
  have e' : value v B i 2 = value v A i 2 := by rw [value,value,e]
  have p : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith only [eq A,eq B,e']

def enough (v : V m) (A : Assignment m) (i : Fin 3) (H : ℝ) : Prop :=
  H ≤ value v A i 0 ∨ ∃ L : ℝ, 0 ≤ L ∧ (∀ t, A t ≠ 2 → |v i t| ≤ L) ∧
    2*H + 3*L ≤ value v A i 0 + value v A i 1

theorem witness (v : V m) (A : Assignment m) (i j : Fin 3) (H : ℝ)
    (ij : i ≠ j) (hi : i ≠ 2) (hj : j ≠ 2)
    (start : ∃ D, value v D 2 2 = value v A 2 2 ∧ value v D i i = value v A i 0 ∧
      fails v D i j)
    (h : enough v A i H) :
    ∃ D, value v A 2 2 ≤ value v D 2 2 ∧ H ≤ value v D i i ∧ fails v D i j := by
  classical
  by_cases base : H ≤ value v A i 0
  · obtain ⟨D,eq,eqi,bad⟩ := start
    exact ⟨D,eq.ge,base.trans_eq eqi.symm,bad⟩
  obtain ⟨L,hL,small,high⟩ := h.resolve_left base
  let S := univ.filter fun B : Assignment m => (∀ t, B t = 2 ↔ A t = 2) ∧
    value v B i i < H
  have hn : S.Nonempty := by
    let D : Assignment m := fun t => if A t = 2 then 2 else if A t = 0 then i else j
    have same (t) : D t = 2 ↔ A t = 2 := by
      by_cases h : A t = 2
      · simp [D,h]
      by_cases z : A t = 0 <;> simp [D,h,z,hi,hj]
    have fb : allocation_bundle D i = allocation_bundle A 0 := by
      ext t
      by_cases h : A t = 2
      · simp [allocation_bundle,D,h,Ne.symm hi]
      by_cases z : A t = 0 <;> simp [allocation_bundle,D,h,z,Ne.symm ij]
    refine ⟨D,mem_filter.mpr ⟨mem_univ _,same,?_⟩⟩
    rw [value,fb]
    exact lt_of_not_ge base
  obtain ⟨B,hB,top⟩ := exists_max_image S (fun D => value v D i i) hn
  obtain ⟨same,low⟩ := (mem_filter.mp hB).2
  have sumB := totals v A B i j ij hi hj same
  have better : value v B i i < value v B i j := by linarith only [hL,low,sumB,high]
  have move : ∃ t, (B t = i ∧ v i t < 0) ∨ (B t = j ∧ 0 < v i t) := by
    by_contra no
    have rel : 0 ≤ value v B i i := sum_nonneg fun t ht => le_of_not_gt fun e =>
      no ⟨t,Or.inl ⟨(mem_filter.mp ht).2,e⟩⟩
    have rel' : value v B i j ≤ 0 := sum_nonpos fun t ht => le_of_not_gt fun e =>
      no ⟨t,Or.inr ⟨(mem_filter.mp ht).2,e⟩⟩
    exact better.not_ge (rel'.trans rel)
  obtain ⟨t,ht⟩ := move
  let k := if B t = i then j else i
  let D := Function.update B t k
  have nt : B t ≠ 2 := by rcases ht with h|h; exact h.1.trans_ne hi; exact h.1.trans_ne hj
  have nk : k ≠ 2 := by unfold k; split <;> assumption
  have dt (x) : D x = 2 ↔ A x = 2 := by
    rw [← same]
    by_cases e : x = t
    · subst x; simp [D,nk,nt]
    simp [D,e]
  have gain : value v B i i < value v D i i ∧ value v D i i ≤ value v B i i + L := by
    have b := abs_le.mp (small t (mt (same t).mpr nt))
    unfold D
    rw [change_owner,mute_value]
    rcases ht with ⟨e,neg⟩|⟨e,pos⟩ <;> simp only [k,e,ite_true,if_neg ij.symm] <;> constructor <;> linarith
  have up : H ≤ value v D i i := le_of_not_gt fun l =>
    gain.1.not_ge (top D (mem_filter.mpr ⟨mem_univ _,dt,l⟩))
  have eq2 : allocation_bundle D 2 = allocation_bundle A 2 := by
    ext x; simp [allocation_bundle,dt]
  have sumD := totals v A D i j ij hi hj dt
  have gap : value v D i i + L < value v D i j := by
    linarith only [high,low,gain.2,sumD]
  refine ⟨D,by rw [value,value,eq2],up,by linarith only [gap,hL],?_⟩
  intro x hx
  rw [erase_value,erase_value]
  rcases mem_union.mp hx with hx|hx
  · have e : D x = i := (mem_filter.mp hx).2
    have b := abs_le.mp (small x (mt (dt x).mpr (e.trans_ne hi)))
    rw [if_pos e,if_neg (e.trans_ne ij)]; linarith
  have e : D x = j := (mem_filter.mp hx).2
  have b := abs_le.mp (small x (mt (dt x).mpr (e.trans_ne hj)))
  rw [if_neg (e.trans_ne ij.symm),if_pos e]; linarith
end MannaThreshold

open MannaThreshold Finset MixedManna MannaSplit MannaWindow

theorem mixed_manna_price_window_small_items (m : ℕ) (v : MannaThreshold.V m)
    (g c : Fin m) (A : Corners m) (same : MannaCycle.same v)
    (hc : cell v g c A) (bad : fails v (A false false) 0 1)
    (H K : ℝ)
    (a : MannaThreshold.enough v (A false false) 0 H)
    (b : MannaThreshold.enough v (A false false) 1 K)
    (left : ∀ S : Finset (Fin m), c ∈ S → (∑ t ∈ S, v 0 t) ≤ H)
    (right : ∀ S : Finset (Fin m), c ∈ S → (∑ t ∈ S, v 1 t) ≤ K)
    (center : ∀ S : Finset (Fin m), c ∈ S → g ∉ S →
      (∑ t ∈ S, v 2 t) < value v (A false false) 2 2) :
    rescue v A := by
  obtain ⟨B,hB,up,_,beat0,beat1⟩ := mixed_manna_price_pair_band m v _
    same (hc.2.2.2.2 false false) bad
  obtain ⟨L,l2,l0,lf⟩ := MannaThreshold.witness v _ 0 1 H
    (by decide) (by decide) (by decide) ⟨A false false,rfl,rfl,bad⟩ a
  obtain ⟨R,r2,r1,rf⟩ := MannaThreshold.witness v _ 1 0 K
    (by decide) (by decide) (by decide) (MannaBand.reverseAt _ _ (hc.2.2.2.2 false false) bad) b
  have b0 := l0.trans_lt (beat0 L l2 lf)
  have b1 := r1.trans_lt (beat1 R r2 rf)
  have forbid (i : Fin 3) (hi : i ≠ 2) (S : Finset (Fin m)) (cs : c ∈ S) :
      (∑ t ∈ S, v i t) < value v B i i := by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact (left S cs).trans_lt b0
    exact (right S cs).trans_lt b1
  have bc : B c = 2 := by
    by_contra h
    exact lt_irrefl _ (forbid (B c) h (allocation_bundle B (B c)) (by simp [allocation_bundle]))
  have bg : B g = 2 := by
    by_contra h
    exact hB.1.not_gt (center (allocation_bundle B 2) (by simp [allocation_bundle,bc])
      (by simp [allocation_bundle,h]))
  refine ⟨B,?_,hB.2.1,up.le,?_,?_⟩
  · intro i j
    by_contra! fail
    have f : fails v B i j := fail
    have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ f.1
    by_cases hj : j = 2
    · subst j
      have p := forbid i ne ((allocation_bundle B 2).erase g)
        (by simp [allocation_bundle,bc,hc.1.symm])
      rw [erase_value,if_pos bg] at p
      have q := MannaPayer.eraseFail _ _ _ _ f g
      rw [if_neg (bg.trans_ne ne.symm),if_pos bg] at q
      linarith only [p,q]
    by_cases hi : i = 2
    · subst i
      have nc : c ∉ allocation_bundle B j := by simp [allocation_bundle,bc,Ne.symm hj]
      have p := (center (insert c (allocation_bundle B j)) (mem_insert_self _ _)
        (by simp [allocation_bundle,hc.1,bg,Ne.symm hj])).trans_le hB.1
      rw [sum_insert nc] at p
      have q := MannaPayer.eraseFail _ _ _ _ f c
      rw [if_pos bc,if_neg (bc.trans_ne (Ne.symm hj))] at q
      unfold value at q p
      linarith only [p,q]
    have pair : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact lt_irrefl _ (beat0 B hB.1 f)
    exact lt_irrefl _ (beat1 B hB.1 f)
  · exact (forbid 1 (by decide) (allocation_bundle (A true true) 1)
      (by simp [allocation_bundle,hc.2.2.1])).le
  exact (center (allocation_bundle (A true false) 2)
    (by simp [allocation_bundle,hc.2.2.1]) (by simp [allocation_bundle,hc.2.1])).le.trans hB.1
