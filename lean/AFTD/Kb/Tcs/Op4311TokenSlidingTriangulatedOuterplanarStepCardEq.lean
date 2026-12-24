import AFTD.Prelude
import AFTD.Kb.Tcs.TokenSlideStep

/-!
# op_4311_token_sliding_triangulated_outerplanar_step_card_eq

Topic: graphs   Node: 5629c55c103d

Provenance: helper lemma. arXiv:2612.35252 Sec. 2

A single token-slide step preserves the cardinality of the independent set.
-/

/-- Token sliding preserves the number of tokens at each step. -/
theorem op_4311_token_sliding_triangulated_outerplanar_step_card_eq
  {V : Type*} [DecidableEq V] (G : SimpleGraph V) (I J : Finset V)
  (h : token_slide_step G I J) : I.card = J.card := by
  rcases h with ⟨-, -, u, v, hu, hv, -, rfl⟩
  rw [Finset.card_insert_of_notMem (fun h => hv (Finset.mem_of_mem_erase h)),
      Finset.card_erase_add_one hu]
