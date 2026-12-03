import AFTD.Prelude

/-!
# graph_glue_at_root

Topic: graphs   Node: 15d89aca3e8f

Provenance: helper lemma. Single-root gluing for the re-hanging argument toward arXiv:2612.00029, Conjecture 1.

Glue rooted graph K to graph H by identifying r in K with x in H. The vertex type consists of all of H and all nonroot vertices of K; preserve both edge relations and join x to each K neighbor of r.
-/

def graph_glue_at_root{V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) :
    SimpleGraph (V ⊕ {w : W // w ≠ r}) :=
  SimpleGraph.fromRel fun a b =>
    match a,b with
    | .inl u, .inl v => H.Adj u v
    | .inr u, .inr v => K.Adj u.1 v.1
    | .inl u, .inr v => u=x ∧ K.Adj r v.1
    | .inr u, .inl v => v=x ∧ K.Adj u.1 r
