import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsParetoOptimalGoods
import AFTD.Kb.GameTheoryEconomics.ParetoDominatesGoods
import AFTD.Kb.GameTheoryEconomics.GoodsUtility

/-!
# op_4896_partial_identical_valuations_pareto_optimal

Topic: fair_division   Node: 0532bcf033de

Provenance: helper lemma. folklore

For two agents and m goods, if both agents have identical utility functions (u 0 g = u 1 g for all g : Fin m), then every allocation σ : Fin m → Fin 2 is Pareto optimal (is_pareto_optimal_goods u σ).
-/

lemma op_4896_partial_identical_valuations_pareto_optimal_sum_goods_utility {m : ℕ}
    (u : Fin 2 → Fin m → ℝ) (h_ident : ∀ g, u 0 g = u 1 g)
    (σ : Fin m → Fin 2) :
    ∑ i : Fin 2, goods_utility u σ i = ∑ g : Fin m, u 0 g := by
  have hu : ∀ (i : Fin 2) (g : Fin m), u i g = u 0 g := by
    intro i g
    fin_cases i
    · rfl
    · exact (h_ident g).symm
  simp only [goods_utility, additive_valuation, bundle_of]
  have h_inner : ∀ i : Fin 2, (∑ j ∈ Finset.univ.filter fun x => σ x = i, u i j) =
      (∑ j ∈ Finset.univ.filter fun x => σ x = i, u 0 j) := by
    intro i
    apply Finset.sum_congr rfl
    intro j _
    exact hu i j
  simp_rw [h_inner]
  exact Finset.sum_fiberwise Finset.univ σ (u 0)

/-- For two agents with identical additive utilities, every allocation is Pareto optimal. -/
theorem op_4896_partial_identical_valuations_pareto_optimal {m : ℕ}
    (u : Fin 2 → Fin m → ℝ) (h_ident : ∀ g, u 0 g = u 1 g)
    (σ : Fin m → Fin 2) :
    is_pareto_optimal_goods u σ := by
  intro h
  rcases h with ⟨τ, ⟨hle, hlt⟩⟩
  have h_sum_lt : ∑ i : Fin 2, goods_utility u σ i < ∑ i : Fin 2, goods_utility u τ i := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    obtain ⟨i, hi⟩ := hlt
    fin_cases i
    · dsimp at hi
      have h1 := hle 1
      linarith
    · dsimp at hi
      have h0 := hle 0
      linarith
  have h_sum_σ := op_4896_partial_identical_valuations_pareto_optimal_sum_goods_utility u h_ident σ
  have h_sum_τ := op_4896_partial_identical_valuations_pareto_optimal_sum_goods_utility u h_ident τ
  rw [h_sum_σ, h_sum_τ] at h_sum_lt
  exact lt_irrefl _ h_sum_lt
