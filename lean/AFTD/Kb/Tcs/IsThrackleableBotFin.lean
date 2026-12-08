import AFTD.Prelude
import AFTD.Kb.Tcs.IsThrackleable
import AFTD.Kb.Tcs.IsProperCrossingAt

/-!
# is_thrackleable_bot_fin

Topic: graphs   Node: 2c175be2b1f0

Provenance: helper lemma. sanity lemma for the thrackle definitions used to state OP-3126 (arXiv:2612.06932 (Decagon pairs and an improved upper bound for thrackleable graphs))

For every n the edgeless graph on Fin n is thrackleable.
-/

theorem is_thrackleable_bot_fin (n : ℕ) : IsThrackleable (⊥ : SimpleGraph (Fin n)) := by
  refine ⟨fun i => ((i : ℕ), 0), fun _ _ => 0, ?_, ?_, ?_⟩
  · intro i j h
    simp only [Prod.mk.injEq, Nat.cast_inj, and_true] at h
    exact Fin.ext h
  · intro e he; simp at he
  · intro e he; simp at he
