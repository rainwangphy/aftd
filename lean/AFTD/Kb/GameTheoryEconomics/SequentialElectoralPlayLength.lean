import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SequentialElectoralPlay

/-!
# sequential_electoral_play_length

Topic: equilibria   Node: 9821384464e1

Provenance: helper lemma. Helper for OP-3782, arXiv:2612.23214, Section 2 and Remark 3. The uniform game uses the exact midpoint formula and observes every earlier action.

Playing k more moves with any pure profile σ from any history h gives a list of length h.length + k.
-/

theorem sequential_electoral_play_length (σ : List (Option ℝ) → Option ℝ) (k : ℕ)
    (h : List (Option ℝ)) : (sequential_electoral_play σ k h).length = h.length + k := by
  unfold sequential_electoral_play
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', List.length_append, ih]; rfl
