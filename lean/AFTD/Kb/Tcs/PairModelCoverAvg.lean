import AFTD.Prelude
import AFTD.Kb.Tcs.DirectedMultigraph

/-!
# pair_model_cover_avg

Topic: information   Node: e4c4c16b7e56

Provenance: formalization of a published result. Source: arXiv:2612.35983 Def. 2.7, The Geometry of Exact Recovery in Belief Propagation

The m-sheeted cover average partition function of a q-state pair model on a directed multigraph G on finite types V and E, defined as a multivariate polynomial with complex coefficients over the variable set (V × Fin q) ⊕ (E × Fin q × Fin q) representing indeterminates for vertex and edge weights. For m = 0 it is 1, and for m > 0 it is (m! ^ |E|)⁻¹ times the sum over all edge permutation families π : E → Equiv.Perm (Fin m) and spin configurations σ : V × Fin m → Fin q of the product of vertex variables X(Sum.inl(v, σ(v, k))) over v ∈ V, k ∈ Fin m and edge variables X(Sum.inr(e, σ(G.src e, k), σ(G.tgt e, π e k))) over e ∈ E, k ∈ Fin m.
-/

open scoped BigOperators in
/-- Cover average partition function A_m of a q-state pair model on a directed multigraph G. -/
noncomputable def pair_model_cover_avg
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (q : ℕ) (m : ℕ) :
    MvPolynomial ((V × Fin q) ⊕ (E × Fin q × Fin q)) ℂ :=
  if m = 0 then 1
  else
    ((m.factorial : ℂ) ^ (Fintype.card E))⁻¹ •
      ∑ π : E → Equiv.Perm (Fin m),
        ∑ σ : (V × Fin m) → Fin q,
          (∏ v : V, ∏ k : Fin m, MvPolynomial.X (Sum.inl (v, σ (v, k)))) *
          (∏ e : E, ∏ k : Fin m, MvPolynomial.X (Sum.inr (e, σ (G.src e, k), σ (G.tgt e, π e k))))
