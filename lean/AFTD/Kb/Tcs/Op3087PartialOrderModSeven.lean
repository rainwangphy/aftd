import AFTD.Prelude
import AFTD.Kb.Tcs.IsIteratedK35Obstruction
import AFTD.Kb.Tcs.IsPriceEightBase

/-!
# op_3087_partial_order_mod_seven

Topic: graphs   Node: d1a5d3e8fd9e

Provenance: formalization of a published result. Source: arXiv:2611.26556: 'Edge cuts of bounded degree in sparse graphs'

Every iterated K_{3,5} obstruction has its number of vertices congruent to 8 modulo 7.
-/

open scoped Classical in
/-- OP-3087 (partial): The order of any iterated K_{3,5} obstruction is congruent to 8 modulo 7. -/
theorem op_3087_partial_order_mod_seven
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b : V)
    (hG : is_iterated_k35_obstruction G a b) :
    Fintype.card V % 7 = 8 % 7 := by
  rcases hG with ⟨V₀, _, _, hV₀_card, _, _, k, C, U, _, _, hCU, hCU_card, hV₀_disj, h_disj, huniv, _, _⟩
  have h_bU : (Finset.biUnion (Finset.univ : Finset (Fin k)) (fun i => C i ∪ U i)).card = k * 7 := by
    rw [Finset.card_biUnion]
    · have h_each : ∀ i ∈ (Finset.univ : Finset (Fin k)), (C i ∪ U i).card = 7 := by
        intro i _
        rw [Finset.card_union_of_disjoint (hCU i)]
        rcases hCU_card i with ⟨_, _⟩
        omega
      rw [Finset.sum_congr rfl h_each]
      simp
    · intro i _ j _ hij
      exact h_disj i j hij
  have h_disj_V₀ : Disjoint V₀ (Finset.biUnion Finset.univ (fun i => C i ∪ U i)) := by
    rw [Finset.disjoint_biUnion_right]
    intro i _
    exact (hV₀_disj i).symm
  have h_card_univ : (Finset.univ : Finset V).card = 8 + k * 7 := by
    rw [huniv, Finset.card_union_of_disjoint h_disj_V₀, hV₀_card, h_bU]
  change (Finset.univ : Finset V).card % 7 = 8 % 7
  rw [h_card_univ]
  omega
