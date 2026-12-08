import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanDeepPeelingRound
import AFTD.Kb.Tcs.RecamanShallowTaggedFactorExclusions

/-!
# recaman_peeling_tag

Topic: combinatorics   Node: 4d7c4fde0c63

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The tagged interval and finite peeling dictionary are internal reductions.

Tag step i by A if it was assigned to a deep target before round k. Use the shallow tag for every other step.
-/

noncomputable def recaman_peeling_tag {N : ℕ} (u : Fin (N+1) → ℤ) (k i : ℕ) : Char := by
  classical
  exact if h : i<N then
    if (⟨i,h⟩ : Fin N)∈(recaman_deep_peeling_round u k).2 then 'A' else ShallowTag.tag u i
  else ShallowTag.tag u i
