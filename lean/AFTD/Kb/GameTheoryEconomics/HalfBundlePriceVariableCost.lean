import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleKnapsackRounding
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceVariableCostSchedule
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_price_variable_cost

Topic: fair_division   Node: 0f1e8a4d6c98

Provenance: original. Related work: OP-4146, one price threshold per agent. The motivating arXiv:2612.31277 gives a share guarantee in Lemma 3.1. The earlier weighted deletion criterion requires compatible cost bounds across rows.

For finitely many agents Fin n, goods Fin m and a subset R of agents, let p, f and u be real functions of agent and bundle. Let w assign nonnegative real costs to goods. On R let positive costs k, nonnegative price thresholds z and positive entitlement bounds b be given with sum of b on R at most one. For each i in R, the masses p(i,S) are a probability distribution on all subsets S, each good has total request mass at most b(i), all allocation prices f(i,X) are nonnegative and the total mass x(i) of requests with u(i,S) at least z(i) is positive. For each i in R, every request S with positive p(i,S) mass and u(i,S) ≥ z(i) and every subset T of S of total cost strictly less than k(i), assume there is a subset A of S disjoint from T with total cost at most k(i) and f(i,A) at least z(i). Then some family of pairwise disjoint sets X indexed by all n agents has total f(i,X(i)) over R at least 6/7 times the sum over R of z(i)x(i).
-/

open Finset
set_option maxHeartbeats 1500000

theorem half_bundle_price_variable_cost
    {n m : ℕ} (R : Finset (Fin n)) (b k z : Fin n → ℝ) (w : Fin m → ℝ)
    (p f u : Fin n → Finset (Fin m) → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hk : ∀ i ∈ R, 0 < k i) (hz : ∀ i ∈ R, 0 ≤ z i)
    (hb : ∀ i ∈ R, 0 < b i) (hs : ∑ i ∈ R, b i ≤ 1)
    (hp : ∀ i ∈ R, p i ∈ Lottery ℝ (Finset (Fin m)))
    (hl : ∀ i ∈ R, ∀ e, (∑ S, if e ∈ S then p i S else 0) ≤ b i)
    (ht : ∀ i ∈ R, 0 < ∑ S, if z i ≤ u i S then p i S else 0)
    (hf : ∀ i ∈ R, ∀ X, 0 ≤ f i X)
    (hwin : ∀ i ∈ R, ∀ S T, 0 < p i S → z i ≤ u i S → T ⊆ S →
      (∑ e ∈ T, w e) < k i →
      ∃ A, A ⊆ S ∧ Disjoint A T ∧ (∑ e ∈ A, w e) ≤ k i ∧ z i ≤ f i A) :
    ∃ X : Fin n → Finset (Fin m),
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
      6/7 * (∑ i ∈ R, z i * (∑ S, if z i ≤ u i S then p i S else 0)) ≤ ∑ i ∈ R, f i (X i) := by
  classical
  let x (i : Fin n) := ∑ S, if z i ≤ u i S then p i S else 0
  let h (i) := min 1 (b i / x i)
  have hx (i) (hi : i ∈ R) : 0 ≤ x i ∧ x i ≤ 1 := by
    refine ⟨(ht i hi).le,le_trans ?_ (hp i hi).2.le⟩
    refine sum_le_sum fun S _ => ?_
    split
    · exact le_rfl
    exact (hp i hi).1 _
  have hh (i) (hi : i ∈ R) : 0 < h i ∧ h i ≤ 1 :=
    ⟨lt_min zero_lt_one (div_pos (hb i hi) (ht i hi)),min_le_left _ _⟩
  have hc : ∑ i ∈ R, h i * x i ≤ 1 := by
    refine le_trans (sum_le_sum fun i hi => ?_) hs
    exact (le_div_iff₀ (show 0 < x i from ht i hi)).mp (min_le_right _ _)
  obtain ⟨G,hG,hfit,hval⟩ := half_bundle_knapsack_rounding R h z x hh hz hx hc
  have cap (i) (hi : i ∈ G) : h i = 1 ∨ b i ≤ h i*x i := by
    rcases le_total 1 (b i / x i) with h1|h1
    · exact Or.inl (min_eq_left h1)
    right
    unfold h
    rw [min_eq_right h1,div_mul_cancel₀ _ (show 0 < x i from ht i (hG hi)).ne']
  obtain ⟨X,hdis,hX,_⟩ := half_bundle_price_variable_cost_schedule G b k z h w p f u hw
    (fun i hi => hk i (hG hi)) (fun i hi => (hh i (hG hi)).1)
    (fun i hi => (hp i (hG hi)).1) (fun i hi => hl i (hG hi))
    (fun i hi => ht i (hG hi)) cap hfit (fun i hi => hwin i (hG hi))
  refine ⟨X,hdis,hval.trans ?_⟩
  exact (sum_le_sum (fun i hi => (hX i hi).2)).trans
    (sum_le_sum_of_subset_of_nonneg hG (fun i hi _ => hf i hi _))
