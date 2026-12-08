import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanExactAreaCharge

/-!
# recaman_shallow_area_assignment

Topic: combinatorics   Node: 2bb40b39a8e8

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

Choose the latest eligible exact-area descent for a target when one exists, and the target index otherwise.
-/

noncomputable def recaman_shallow_area_assignment {N : ℕ} (u : Fin (N+1) → ℤ) (t : Fin N) : Fin N := by
  classical
  let S := Finset.univ.filter (fun d => recaman_exact_area_charge u t d)
  exact if h : S.Nonempty then S.max' h else t
