import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsIndependenceSystem
import AFTD.Kb.GameTheoryEconomics.IsKSystemOn
import AFTD.Kb.Optimization.IndependenceSystemExistsBasisSuperset

/-!
# k_system_feasible_card_le_mul_basis

Topic: submodular   Node: 9c95ec21bbf8

Provenance: helper lemma. arXiv:2612.12415 Appendix A

Let α be a type with decidable equality, I an independence system on Finset α, and k a real number. If I is a k-system on a finite subset E, then for any finite subsets U, B, X of α with U ⊆ E, where B is a basis of U (meaning B ⊆ U, I B, and any B' ⊆ U with I B' and B ⊆ B' satisfies B' = B), and X ⊆ U with I X, the cardinality of X satisfies (|X| : ℝ) ≤ k * (|B| : ℝ).
-/

open Finset in
/-- In a k-system, every feasible subset has cardinality at most k times the cardinality of any basis. -/
theorem k_system_feasible_card_le_mul_basis {α : Type*} [DecidableEq α]
    (I : Finset α → Prop) (hI : is_independence_system I)
    (k : ℝ) (E : Finset α) (hk : is_k_system_on I k E)
    (U B X : Finset α) (hUE : U ⊆ E)
    (hB : B ⊆ U ∧ I B ∧ ∀ B' : Finset α, B' ⊆ U → I B' → B ⊆ B' → B' = B)
    (hXU : X ⊆ U) (hIX : I X) :
    (X.card : ℝ) ≤ k * (B.card : ℝ) := by
  obtain ⟨B', hB'U, hIB', hmax', hXB'⟩ :=
    independence_system_exists_basis_superset I hI U X hXU hIX
  have hB'base : B' ⊆ U ∧ I B' ∧ ∀ B'' : Finset α, B'' ⊆ U → I B'' → B' ⊆ B'' → B'' = B' :=
    ⟨hB'U, hIB', hmax'⟩
  have hle : (B'.card : ℝ) ≤ k * (B.card : ℝ) := hk U hUE B' B hB'base hB
  have hcard : (X.card : ℝ) ≤ (B'.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hXB'
  linarith
