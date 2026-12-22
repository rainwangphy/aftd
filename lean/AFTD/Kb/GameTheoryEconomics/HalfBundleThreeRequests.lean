import AFTD.Prelude

/-!
# half_bundle_three_requests

Topic: fair_division   Node: 74bf5ffcb167

Provenance: original. Related work: OP-4146, proposed here. Compare arXiv:2612.31277, Lemma 3.1 and Appendix A, on success relative to the AnyPrice share.

The function half_bundle_three_requests takes an agent i in Fin 3 and a bundle S of goods from Fin 3, and returns its real probability mass in ℝ. If i = 2, it is one third for the full bundle, two thirds for the empty bundle and zero otherwise. For either other agent it is one third on each singleton and zero on every other bundle.
-/

noncomputable def half_bundle_three_requests (i : Fin 3) (S : Finset (Fin 3)) : ℝ :=
  if i = 2 then (if Finset.univ = S then 1/3 else 0) + (if ∅ = S then 2/3 else 0)
  else ∑ j : Fin 3, if {j} = S then 1/3 else 0
