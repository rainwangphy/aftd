import AFTD.Prelude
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
import AFTD.Kb.GameTheoryEconomics.MixedMannaPricePairBand
import AFTD.Kb.GameTheoryEconomics.MixedMannaHalfSwap
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowOfBundlePrices

/-!
# mixed_manna_half_swap_window

Topic: fair_division   Node: 75f09c1af546

Provenance: helper lemma. OP-13, arXiv:1807.10684. IN-3215. Half-swap loss test in 86483, 86492, 86503, 86505 and 86510.

For a price square on three rows with good g of positive price P and other pivot c of price -Q, assume EF1 fails from 0 toward 1 at 00 and from 1 toward 0 at 11. Let X,Y be the leaf bundles in 00, write x,y,h for the own utilities, and put r equal to the value of X to leaf 1. Suppose h-P ≤ r and x+y-r ≤ h+Q. Let T be half the sum of the values of X and Y in rows 0 and 1. Suppose the only bundle worth at least h to agent 2 and leaving outside it a sum of the larger leaf bids at least T is the original bundle of agent 2. Then the window has a complete EF1 and Pareto-efficient allocation meeting the three corner floors.
-/

open Finset MannaWindow MixedManna MannaSplit MannaHalves
set_option maxHeartbeats 1800000
namespace MannaHalves
variable {m : ℕ}

theorem cap (v : Profile m) (B : Assignment m) :
    value v B 0 0 + value v B 1 1 ≤
      ∑ t ∈ (allocation_bundle B 2)ᶜ, max (v 0 t) (v 1 t) := by
  have e : (allocation_bundle B 2)ᶜ = allocation_bundle B 0 ∪ allocation_bundle B 1 := by
    ext t
    simp [allocation_bundle]
    omega
  have d : Disjoint (allocation_bundle B 0) (allocation_bundle B 1) := by
    rw [disjoint_left]
    intro t
    simp [allocation_bundle]
    omega
  rw [e,sum_union d]
  exact add_le_add (sum_le_sum fun t _ => le_max_left _ _) (sum_le_sum fun t _ => le_max_right _ _)

theorem shield (v : Profile m) (A B : Assignment m) (g c : Fin m)
    (top : ∀ t i, v i t ≤ v (A t) t)
    (gg : A g = 2) (cc : A c = 2)
    (same : keep A B) (b0 : value v A 0 0 < value v B 0 0)
    (b1 : value v A 1 0 < value v B 1 1)
    (fair01 : ¬ fails v B 0 1 ∧ ¬ fails v B 1 0)
    (low : value v A 2 2 - v 2 g ≤ value v A 1 0)
    (high : value v A 0 0 + value v A 1 1 - value v A 1 0 ≤ value v A 2 2 - v 2 c) :
    fair v B := by
  let p (t) := v (A t) t
  let bill (D : Assignment m) (i : Fin 3) := ∑ t ∈ allocation_bundle D i, p t
  have fixed (i) : bill A i = value v A i i := by
    apply sum_congr rfl
    intro t ht
    simp only [p,(mem_filter.mp ht).2]
  have upper (i j : Fin 3) : value v B i j ≤ bill B j := sum_le_sum (fun t _ => top t i)
  have eq : allocation_bundle B 2 = allocation_bundle A 2 := by ext t; simp [allocation_bundle,same t]
  have center : value v B 2 2 = value v A 2 2 := by rw [value,value,eq]
  have bill2 : bill B 2 = value v A 2 2 := by rw [← fixed]; simp only [bill,eq]
  have xy : bill B 0 + bill B 1 + bill B 2 = bill A 0 + bill A 1 + bill A 2 := by
    rw [← Fin.sum_univ_three (bill B),← Fin.sum_univ_three (bill A)]
    exact (MannaBundlePrices.bill p B).trans (MannaBundlePrices.bill p A).symm
  rw [fixed,fixed,fixed,bill2] at xy
  have t : value v A 1 0 ≤ value v A 0 0 := by
    rw [← fixed]
    exact sum_le_sum fun x _ => top x 1
  intro i j
  by_contra! bad
  have f : fails v B i j := bad
  have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ f.1
  by_cases hj : j = 2
  · subst j
    have bg := (same g).mpr gg
    have h := MannaPayer.eraseFail _ _ _ _ f g
    rw [if_pos bg,if_neg (bg.trans_ne ne.symm)] at h
    have priced : value v B i 2 - v i g ≤ value v A 2 2 - v 2 g := by
      have l : (∑ x ∈ (allocation_bundle B 2).erase g, v i x) ≤
          ∑ x ∈ (allocation_bundle B 2).erase g, v 2 x := by
        apply sum_le_sum
        intro x hx
        have he := (same x).mp (mem_filter.mp (mem_of_mem_erase hx)).2
        simpa only [he] using top x i
      rwa [erase_value,erase_value,if_pos bg,if_pos bg,center] at l
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl|rfl <;> linarith
  by_cases hi : i = 2
  · subst i
    have bc := (same c).mpr cc
    have h := MannaPayer.eraseFail _ _ _ _ f c
    rw [if_pos bc,if_neg (bc.trans_ne (Ne.symm hj))] at h
    have cases : j = 0 ∨ j = 1 := by omega
    rcases cases with rfl|rfl <;> linarith [upper 0 0,upper 1 1,upper 2 0,upper 2 1]
  have cases : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact fair01.1 f
  exact fair01.2 f
end MannaHalves

theorem mixed_manna_half_swap_window (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (g c : Fin m) (A : MannaWindow.Corners m)
    (hc : MannaWindow.cell v g c A) (pg : 0 < v 2 g)
    (left : MannaSplit.fails v (A false false) 0 1)
    (rev : MannaSplit.fails v (A true true) 1 0)
    (low : MixedManna.value v (A false false) 2 2 - v 2 g ≤ MixedManna.value v (A false false) 1 0)
    (high : MixedManna.value v (A false false) 0 0 + MixedManna.value v (A false false) 1 1 -
        MixedManna.value v (A false false) 1 0 ≤ MixedManna.value v (A false false) 2 2 - v 2 c)
    (isolate : ∀ S : Finset (Fin m),
      MixedManna.value v (A false false) 2 2 ≤ (∑ t ∈ S, v 2 t) →
      MixedManna.value v (A false false) 0 0 + MixedManna.value v (A false false) 0 1 +
        MixedManna.value v (A false false) 1 0 + MixedManna.value v (A false false) 1 1 ≤
        2 * (∑ t ∈ Sᶜ, max (v 0 t) (v 1 t)) → S = allocation_bundle (A false false) 2) :
    MannaWindow.rescue v A := by
  obtain ⟨B,po,b0,b1,b2,mass,ef⟩ := mixed_manna_half_swap m v _ (hc.2.2.2.2 false false) left
  have eq := isolate (allocation_bundle B 2) b2
    (mass.trans (mul_le_mul_of_nonneg_left (MannaHalves.cap v B) (by norm_num)))
  have k : keep (A false false) B := by
    intro t
    have h : t ∈ allocation_bundle B 2 ↔ t ∈ allocation_bundle (A false false) 2 := by rw [eq]
    simpa only [allocation_bundle,mem_filter,mem_univ,true_and] using h
  have fair := MannaHalves.shield v _ _ g c (hc.2.2.2.2 false false)
    (hc.2.1 false false) (hc.2.2.1 false false) k b0 b1 (ef B k le_rfl le_rfl) low high
  refine ⟨B,fair,po,b0.le,?_,?_⟩
  · have p := (MannaPayer.compare _ _ _ _ hc _ _ _ _ rev).1
    rw [MannaPayer.restore _ _ _ _ hc true true]
    rw [MannaPayer.restore _ _ _ _ hc false false] at b1
    simp at p b1 ⊢
    linarith
  rw [MannaPayer.restore _ _ _ _ hc true false]
  rw [MannaPayer.restore _ _ _ _ hc false false] at b2
  simp at b2 ⊢
  linarith
