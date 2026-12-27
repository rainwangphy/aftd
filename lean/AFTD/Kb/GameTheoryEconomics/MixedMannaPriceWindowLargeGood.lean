import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_price_window_large_good

Topic: fair_division   Node: 154f215f389c

Provenance: helper lemma. OP-13, arXiv:1807.10684. Large-good escape for mixed_manna_price_window, suggested by the affine eight- and nine-item families and experiments 84757, 84771, 84781.

In a three-agent maximizing price square with moving items g,c, suppose agent 2 owns d in corner 00, values c nonpositively and values d at most as much as g. Write x,y,h for the three own utilities at 00. Assume x ≤ y ≤ x + v₀(d) and y ≤ h − v₂(d) ≤ y + v₀(d). For each row, after excluding g,d and one more item chosen for the row (possibly repeated), suppose the sum of all remaining positive values is at most y. Then there is a complete EF1 Pareto-efficient assignment giving agents 0,1,2 at least their own utilities in corners 00,11,10 respectively.
-/

set_option maxHeartbeats 1400000
namespace MannaTail
open Finset MixedManna MannaWindow
variable {m : ℕ}

theorem cap (v : Fin 3 → Fin m → ℝ) (p : Fin m → ℝ) (a : Fin 3 → ℝ)
    (B : Fin m → Fin 3) (top : ∀ t i, v i t ≤ p t)
    (low : ∀ i, a i ≤ value v B i i) (j : Fin 3) :
    (∑ t ∈ allocation_bundle B j, p t) ≤
      a j + ((∑ t, p t) - ∑ i, a i) := by
  let w := fun k => ∑ t ∈ allocation_bundle B k, p t
  have hw : ∑ k, w k = ∑ t, p t := by
    simp only [w,allocation_bundle,sum_filter]
    rw [sum_comm]
    simp
  have h : ∑ i ∈ univ.erase j, a i ≤ ∑ i ∈ univ.erase j, w i := by
    exact sum_le_sum fun i _ => (low i).trans (sum_le_sum fun t _ => top t i)
  rw [sum_erase_eq_sub (mem_univ j),sum_erase_eq_sub (mem_univ j),hw] at h
  change w j ≤ _
  linarith only [h]

theorem shield (v : Fin 3 → Fin m → ℝ) (p : Fin m → ℝ) (a : Fin 3 → ℝ)
    (B : Fin m → Fin 3) (top : ∀ t i, v i t ≤ p t)
    (low : ∀ i, a i ≤ value v B i i) (D : ℝ)
    (upper : ∀ j, a j + ((∑ t, p t) - ∑ i, a i) ≤ D)
    (tail : ∀ i, ∃ e : Fin m,
      (∑ t ∈ (univ.erase e).filter (fun t => p t < D - a i), max 0 (v i t)) ≤ a i) :
    fair v B := by
  intro i j
  by_cases eq : i = j
  · exact Or.inl (by rw [eq])
  have out : ∀ t ∈ allocation_bundle B j, t ∉ allocation_bundle B i := by
    intro t ht h
    exact eq (((mem_filter.mp h).2 : B t = i).symm.trans (mem_filter.mp ht).2)
  by_cases big : ∃ t ∈ allocation_bundle B j, D - a i ≤ p t
  · obtain ⟨t,ht,hh⟩ := big
    refine Or.inr ⟨t,mem_union.mpr (Or.inr ht),?_⟩
    rw [erase_eq_of_notMem (out t ht)]
    refine (sum_le_sum (fun x _ => top x i)).trans ?_
    rw [sum_erase_eq_sub ht]
    have b := (cap v p a B top low j).trans (upper j)
    exact le_trans (by linarith only [b,hh] :
      (∑ x ∈ allocation_bundle B j, p x) - p t ≤ a i) (low i)
  obtain ⟨e,he⟩ := tail i
  have sub : (allocation_bundle B j).erase e ⊆
      (univ.erase e).filter (fun t => p t < D - a i) := by
    intro t ht
    obtain ⟨hne,hb⟩ := mem_erase.mp ht
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,mem_univ _⟩,lt_of_not_ge
      (fun h => big ⟨t,hb,h⟩)⟩
  have l : (∑ x ∈ (allocation_bundle B j).erase e, v i x) ≤ value v B i i := by
    refine le_trans ?_ (he.trans (low i))
    exact (sum_le_sum (fun t _ => le_max_right 0 (v i t))).trans
      (sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => le_max_left _ _))
  by_cases mem : e ∈ allocation_bundle B j
  · refine Or.inr ⟨e,mem_union.mpr (Or.inr mem),?_⟩
    rw [erase_eq_of_notMem (out e mem)]
    exact l
  rw [erase_eq_of_notMem mem] at l
  exact Or.inl l
end MannaTail

open Finset MixedManna MannaWindow MannaTail

theorem mixed_manna_price_window_large_good (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (g c d : Fin m) (A : MannaWindow.Corners m) (hc : MannaWindow.cell v g c A)
    (hd : A false false d = 2) (q : v 2 c ≤ 0) (p : v 2 d ≤ v 2 g)
    (x y h : ℝ) (hx : MixedManna.value v (A false false) 0 0 = x)
    (hy : MixedManna.value v (A false false) 1 1 = y)
    (hh : MixedManna.value v (A false false) 2 2 = h)
    (xy : x ≤ y) (gain : y ≤ x + v 0 d) (keep : y ≤ h - v 2 d)
    (bal : h - v 2 d ≤ y + v 0 d)
    (tail : ∀ i, ∃ e : Fin m,
      (∑ t ∈ ((Finset.univ.erase g).erase d).erase e, max 0 (v i t)) ≤ y) :
    MannaWindow.rescue v A := by
  let C := Function.update (A false false) d (0 : Fin 3)
  let a := fun i => value v C i i
  let r := fun t => v (A false false t) t
  have top : ∀ t i, v i t ≤ r t := hc.2.2.2.2 false false
  have a0 : a 0 = x + v 0 d := by simp [a,C,change_owner,mute_value,hd,hx]
  have a1 : a 1 = y := by simp [a,C,change_owner,mute_value,hd,hy]
  have a2 : a 2 = h - v 2 d := by simp [a,C,change_owner,mute_value,hd,hh]
  have tot : (∑ t, r t) = x+y+h := by
    have l : (∑ i, value v (A false false) i i) = ∑ t, r t := by
      simp only [value,allocation_bundle,sum_filter,r]
      rw [sum_comm]
      simp
    rw [← l,Fin.sum_univ_three,hx,hy,hh]
  have loss : ((∑ t, r t) - ∑ i, a i) = v 2 d - v 0 d := by
    rw [tot,Fin.sum_univ_three,a0,a1,a2]
    ring
  have lo (i) : y ≤ a i := by
    fin_cases i <;> simp [a0,a1,a2,gain,keep]
  have up (j) : a j + ((∑ t, r t) - ∑ i, a i) ≤ y + v 2 d := by
    rw [loss]
    fin_cases j <;> simp only [Fin.zero_eta,Fin.reduceFinMk,a0,a1,a2] <;> linarith
  have cut (i) : ∃ e : Fin m, (∑ t ∈ (univ.erase e).filter
      (fun t => r t < y + v 2 d - a i), max 0 (v i t)) ≤ a i := by
    obtain ⟨e,he⟩ := tail i
    refine ⟨e,le_trans ?_ (he.trans (lo i))⟩
    apply sum_le_sum_of_subset_of_nonneg _ (fun t _ _ => le_max_left _ _)
    intro t ht
    obtain ⟨ht,lt⟩ := mem_filter.mp ht
    have eqg : r g = v 2 g := by simp [r,hc.2.1]
    have eqd : r d = v 2 d := by simp [r,hd]
    have l : r t < v 2 d := by linarith only [lt,lo i]
    have nd : t ≠ d := fun h => (l.not_ge (by rw [h,eqd]))
    have ng : t ≠ g := fun h => (l.not_ge (by rw [h,eqg]; exact p))
    exact mem_erase.mpr ⟨(mem_erase.mp ht).1,mem_erase.mpr
      ⟨nd,mem_erase.mpr ⟨ng,mem_univ _⟩⟩⟩
  obtain ⟨B,po,low⟩ := improve v C
  refine ⟨B,shield v r a B top low _ up cut,po,?_,?_,?_⟩
  · exact hx.le.trans (xy.trans ((lo 0).trans (low 0)))
  · refine le_trans ?_ ((lo 1).trans (low 1))
    obtain ⟨u,w,z,eq⟩ := price v g c A hc
    rw [← hy,eq,eq]
    simp [MannaPrice.load,q]
  · refine le_trans ?_ (show a 2 ≤ _ from low 2)
    rw [a2,← hh]
    obtain ⟨u,w,z,eq⟩ := price v g c A hc
    rw [eq,eq]
    simp [MannaPrice.load]
    linarith only [p]
