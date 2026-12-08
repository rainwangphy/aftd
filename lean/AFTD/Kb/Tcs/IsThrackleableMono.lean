import AFTD.Prelude
import AFTD.Kb.Tcs.IsThrackleable
import AFTD.Kb.Tcs.IsProperCrossingAt

/-!
# is_thrackleable_mono

Topic: graphs   Node: 219d72a4d134

Provenance: helper lemma. sanity lemma for the thrackle definitions used to state OP-3126 (arXiv:2612.06932 (Decagon pairs and an improved upper bound for thrackleable graphs))

If H ≤ G are simple graphs on the same vertex type and G is thrackleable then H is thrackleable (delete the extra edges from the drawing).
-/

theorem is_thrackleable_mono {V : Type*} {G H : SimpleGraph V} (hHG : H ≤ G)
    (hG : IsThrackleable G) : IsThrackleable H := by
  obtain ⟨pos, arc, h1, h2, h3⟩ := hG
  have hsub : H.edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_subset_edgeSet.mpr hHG
  exact ⟨pos, arc, h1, fun e he => h2 e (hsub he), fun e he f hf => h3 e (hsub he) f (hsub hf)⟩
