import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_window_of_bundle_prices

Topic: fair_division   Node: 39783cbb399e

Provenance: helper lemma. OP-13, arXiv:1807.10684. A sufficient condition for mixed_manna_price_window using signed prices supporting bundles, from experiments 84876, 84882, 84890, 84892 and 84906.

For three additive rows, four reference assignments and a candidate B, suppose B meets the utility floors of agents 0,1,2 at corners 00,11,10 respectively. Suppose signed additive item prices make B EF1 when all agents evaluate by these prices. For each agent, every bundle weakly preferred to its bundle in B costs at least as much, and every strictly preferred bundle costs strictly more. Then an EF1 Pareto-efficient allocation meeting the three floors exists.
-/

set_option maxHeartbeats 1200000
namespace MannaBundlePrices
open Finset MixedManna
variable {m : ℕ}

theorem bill (p : Fin m → ℝ) (B : Fin m → Fin 3) :
    (∑ i, ∑ x ∈ allocation_bundle B i, p x) = ∑ x, p x := by
  simp only [allocation_bundle,sum_filter]
  rw [sum_comm]
  simp
end MannaBundlePrices
open Finset MixedManna MannaBundlePrices

theorem mixed_manna_window_of_bundle_prices (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (A : MannaWindow.Corners m) (B : Fin m → Fin 3) (p : Fin m → ℝ)
    (h0 : MixedManna.value v (A false false) 0 0 ≤ MixedManna.value v B 0 0)
    (h1 : MixedManna.value v (A true true) 1 1 ≤ MixedManna.value v B 1 1)
    (h2 : MixedManna.value v (A true false) 2 2 ≤ MixedManna.value v B 2 2)
    (hf : MixedManna.fair (fun _ => p) B)
    (demand : ∀ i (S : Finset (Fin m)),
      (MixedManna.value v B i i ≤ ∑ t ∈ S, v i t →
        (∑ t ∈ allocation_bundle B i, p t) ≤ ∑ t ∈ S, p t) ∧
      (MixedManna.value v B i i < ∑ t ∈ S, v i t →
        (∑ t ∈ allocation_bundle B i, p t) < ∑ t ∈ S, p t)) :
    MannaWindow.rescue v A := by
  refine ⟨B,?_,?_,h0,h1,h2⟩
  · intro i j
    by_cases e : i = j
    · exact Or.inl (by rw [e])
    have buy (S : Finset (Fin m))
        (h : (∑ t ∈ S, p t) ≤ ∑ t ∈ allocation_bundle B i, p t) :
        (∑ t ∈ S, v i t) ≤ value v B i i :=
      le_of_not_gt fun s => h.not_gt ((demand i S).2 s)
    rcases hf i j with weak|⟨x,hx,price⟩
    · exact Or.inl (buy _ weak)
    refine Or.inr ⟨x,hx,?_⟩
    rcases mem_union.mp hx with hi|hj
    · have hj : x ∉ allocation_bundle B j := fun h =>
        e (((mem_filter.mp hi).2 : B x = i).symm.trans (mem_filter.mp h).2)
      change (∑ t ∈ (allocation_bundle B j).erase x, p t) ≤
        ∑ t ∈ (allocation_bundle B i).erase x, p t at price
      rw [erase_eq_of_notMem hj,sum_erase_eq_sub hi] at price ⊢
      have bought := buy (insert x (allocation_bundle B j)) (by
        rw [sum_insert hj]; linarith only [price])
      rw [sum_insert hj] at bought
      unfold value at bought
      linarith only [bought]
    · have hi : x ∉ allocation_bundle B i := fun h =>
        e (((mem_filter.mp h).2 : B x = i).symm.trans (mem_filter.mp hj).2)
      rw [erase_eq_of_notMem hi] at price ⊢
      exact buy _ price
  · rintro ⟨C,weak,i,strict⟩
    have lt : (∑ j, ∑ t ∈ allocation_bundle B j, p t) <
        ∑ j, ∑ t ∈ allocation_bundle C j, p t :=
      sum_lt_sum (fun j _ => (demand j _).1 (weak j))
        ⟨i,mem_univ _,(demand i _).2 strict⟩
    rw [bill,bill] at lt
    exact lt_irrefl _ lt
