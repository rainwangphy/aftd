import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsCactus
import AFTD.Kb.Tcs.TokenSlideReachable
import AFTD.Kb.Tcs.TokenSlideStep

/-!
# op_4310_token_sliding_cactus_symm

Topic: graphs   Node: adaf14c8f09b

Provenance: helper lemma. arXiv:2612.35252, Section 2

Token-slide reachability on any cactus graph G is symmetric: if independent set J is reachable from I by a sequence of token slides, then I is reachable from J.
-/

lemma op_4310_token_sliding_cactus_symm_step_symm {V : Type*} [DecidableEq V] (G : SimpleGraph V) (I J : Finset V)
    (h : token_slide_step G I J) : token_slide_step G J I := by
  rcases h with ⟨hI, hJ, u, v, huI, hvI, hadj, rfl⟩
  refine ⟨hJ, hI, v, u, ?_, ?_, hadj.symm, ?_⟩
  · exact Finset.mem_insert_self v (I.erase u)
  · rw [Finset.mem_insert, not_or]
    exact ⟨hadj.ne, Finset.notMem_erase u I⟩
  · rw [Finset.erase_insert (by simp [hvI])]
    exact (Finset.insert_erase huI).symm

/-- Token-slide reachability on a cactus graph is symmetric. -/
theorem op_4310_token_sliding_cactus_symm {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hG : simple_graph_is_cactus G) (I J : Finset V) (h : token_slide_reachable G I J) :
    token_slide_reachable G J I := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih =>
    exact ih.head (op_4310_token_sliding_cactus_symm_step_symm G _ _ hbc)
