import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowLargeGood
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare

/-!
# mixed_manna_price_window_large_chore

Topic: fair_division   Node: b480bd623593

Provenance: helper lemma. OP-13, arXiv:1807.10684. Large-chore step for mixed_manna_price_window using the price cap from mixed_manna_price_window_large_good. Example in experiment 85323.

In a three-agent maximizing price square with moving good g valued nonnegatively by 2 and moving chore c, write x,y,h for the three own utilities at 00. Let d be an item of 2 at 00 with v₂(d) ≤ 0 and v₂(c) ≤ v₁(d). After moving d to 1 the own values are a = (x,y+v₁(d),h−v₂(d)) with total price loss L = v₂(d)−v₁(d). Assume aⱼ+L ≤ D ≤ aⱼ−v₂(d) for every j. In each row suppose the sum of negative parts, counted with negative signs, after excluding c,d and one further item chosen for the row, is at least D. Then there is an EF1 Pareto-optimal complete allocation meeting the three own utility floors from 00,11,10 respectively.
-/

open Finset MixedManna MannaWindow MannaTail
set_option maxHeartbeats 1500000
namespace MannaDebt
variable {m : ℕ}

theorem guard (v : Fin 3 → Fin m → ℝ) (p : Fin m → ℝ) (a : Fin 3 → ℝ)
    (B : Fin m → Fin 3) (top : ∀ t i, v i t ≤ p t)
    (low : ∀ i, a i ≤ value v B i i) (D : ℝ)
    (upper : ∀ j, a j + ((∑ t, p t) - ∑ i, a i) ≤ D)
    (c d : Fin m)
    (heavy : ∀ i, D ≤ a i - v i c ∧ D ≤ a i - v i d)
    (tail : ∀ i, ∃ e : Fin m,
      D ≤ ∑ t ∈ ((univ.erase c).erase d).erase e, min 0 (v i t)) : fair v B := by
  intro i j
  by_cases eq : i = j
  · exact Or.inl (by rw [eq])
  have cheap : value v B i j ≤ D :=
    (sum_le_sum (fun t _ => top t i)).trans ((cap v p a B top low j).trans (upper j))
  have out : ∀ t ∈ allocation_bundle B i, t ∉ allocation_bundle B j := by
    intro t ht h
    exact eq (((mem_filter.mp ht).2 : B t = i).symm.trans (mem_filter.mp h).2)
  have cut : ∃ e : Fin m, D ≤ ∑ t ∈ (allocation_bundle B i).erase e, v i t := by
    by_cases h : c ∈ allocation_bundle B i
    · refine ⟨c,?_⟩
      rw [sum_erase_eq_sub h]
      exact (heavy i).1.trans (sub_le_sub (low i) le_rfl)
    by_cases k : d ∈ allocation_bundle B i
    · refine ⟨d,?_⟩
      rw [sum_erase_eq_sub k]
      exact (heavy i).2.trans (sub_le_sub (low i) le_rfl)
    obtain ⟨e,he⟩ := tail i
    have sub : (allocation_bundle B i).erase e ⊆ ((univ.erase c).erase d).erase e := by
      intro t ht
      obtain ⟨te,hb⟩ := mem_erase.mp ht
      have tc : t ≠ c := by rintro rfl; contradiction
      have td : t ≠ d := by rintro rfl; contradiction
      simp [te,tc,td]
    refine ⟨e,he.trans ?_⟩
    have l : (∑ t ∈ (allocation_bundle B i).erase e, -min 0 (v i t)) ≤
        ∑ t ∈ ((univ.erase c).erase d).erase e, -min 0 (v i t) :=
      sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => neg_nonneg.mpr (min_le_left _ _))
    rw [sum_neg_distrib,sum_neg_distrib] at l
    exact (neg_le_neg_iff.mp l).trans (sum_le_sum fun t _ => min_le_right _ _)
  obtain ⟨e,he⟩ := cut
  by_cases h : e ∈ allocation_bundle B i
  · refine Or.inr ⟨e,mem_union.mpr (Or.inl h),?_⟩
    rw [erase_eq_of_notMem (out e h)]
    exact cheap.trans he
  rw [erase_eq_of_notMem h] at he
  exact Or.inl (cheap.trans he)
end MannaDebt

theorem mixed_manna_price_window_large_chore (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (g c d : Fin m) (A : Corners m) (hc : MannaWindow.cell v g c A)
    (hd : A false false d = 2) (pg : 0 ≤ v 2 g)
    (x y h D : ℝ) (hx : value v (A false false) 0 0 = x)
    (hy : value v (A false false) 1 1 = y)
    (hh : value v (A false false) 2 2 = h)
    (debt : v 2 d ≤ 0) (stay : v 2 c ≤ v 1 d)
    (cap0 : x + (v 2 d - v 1 d) ≤ D)
    (cap1 : y + v 2 d ≤ D)
    (cap2 : h - v 1 d ≤ D)
    (low : D + v 2 d ≤ x ∧ D + v 2 d ≤ y + v 1 d ∧ D + v 2 d ≤ h - v 2 d)
    (tail : ∀ i, ∃ e : Fin m,
      D ≤ ∑ t ∈ ((Finset.univ.erase c).erase d).erase e, min 0 (v i t)) :
    rescue v A := by
  let C := Function.update (A false false) d (1 : Fin 3)
  let a := fun i => value v C i i
  let r := fun t => v (A false false t) t
  have top : ∀ t i, v i t ≤ r t := hc.2.2.2.2 false false
  have a0 : a 0 = x := by simp [a,C,change_owner,mute_value,hd,hx]
  have a1 : a 1 = y + v 1 d := by simp [a,C,change_owner,mute_value,hd,hy]
  have a2 : a 2 = h - v 2 d := by simp [a,C,change_owner,mute_value,hd,hh]
  have tot : (∑ t, r t) = x+y+h := by
    have l : (∑ i, value v (A false false) i i) = ∑ t, r t := by
      simp only [value,allocation_bundle,sum_filter,r]
      rw [sum_comm]; simp
    rw [← l,Fin.sum_univ_three,hx,hy,hh]
  have loss : ((∑ t, r t) - ∑ i, a i) = v 2 d - v 1 d := by
    rw [tot,Fin.sum_univ_three,a0,a1,a2]; ring
  have upper (j) : a j + ((∑ t, r t) - ∑ i, a i) ≤ D := by
    rw [loss]
    fin_cases j <;> simp only [Fin.zero_eta,Fin.reduceFinMk,a0,a1,a2] <;> linarith
  have heavy (i) : D ≤ a i - v i c ∧ D ≤ a i - v i d := by
    have l : D + v 2 d ≤ a i := by
      fin_cases i <;> simp [a0,a1,a2,low.1,low.2.1,low.2.2]
    have td (j) : v j d ≤ v 2 d := by simpa only [r,hd] using top d j
    have tc : v i c ≤ v 2 c := by simpa [r,hc.2.2.1] using top c i
    constructor <;> linarith only [l,td i,td 1,tc,stay]
  obtain ⟨B,po,le⟩ := improve v C
  refine ⟨B,MannaDebt.guard v r a B top le D upper c d heavy tail,po,?_,?_,?_⟩
  · exact hx.le.trans (a0.ge.trans (le 0))
  · refine le_trans ?_ (show a 1 ≤ _ from le 1)
    rw [a1,← hy]
    obtain ⟨u,w,z,eq⟩ := price v g c A hc
    rw [eq,eq]; simp [MannaPrice.load]; linarith only [stay]
  · refine le_trans ?_ (show a 2 ≤ _ from le 2)
    rw [a2,← hh]
    obtain ⟨u,w,z,eq⟩ := price v g c A hc
    rw [eq,eq]; simp [MannaPrice.load]; linarith only [pg,debt]
