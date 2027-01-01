import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LinearizedWengerGraph

/-!
# luPaletteGraph

Topic: graphs   Node: 369419c7dbc4

Provenance: original. Related work: AFTD OP-4853. Color restriction proposed here on the model in https://arxiv.org/pdf/2612.15984 §2.

For a field F, natural number k, additive equivalence α from F to itself and finite set S of elements of F, luPaletteGraph F k α S is the undirected simple graph on the same vertices as lazebnik_ustimenko_lambda_graph F k. Its left vertices are the arrays l indexed by Fin (k+1) with l 1 = l 2 and its right vertices are the arrays r indexed by Fin (k+1) with r 1 = 0. It retains exactly the original edges between l and r for which r 0 − α(l 0) belongs to S.
-/

def luPaletteGraph (F : Type*) [Field F] (k : ℕ) (α : F ≃+ F) (S : Finset F) :
    SimpleGraph ({l : Fin (k + 1) → F // l 1 = l 2} ⊕ {r : Fin (k + 1) → F // r 1 = 0}) := SimpleGraph.fromRel (fun x y => match x, y with
    | Sum.inl l, Sum.inr r => (lazebnik_ustimenko_lambda_graph F k).Adj (.inl l) (.inr r) ∧
        r.val 0 - α (l.val 0) ∈ S
    | _, _ => False)
