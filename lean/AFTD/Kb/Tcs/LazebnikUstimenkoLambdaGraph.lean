import AFTD.Prelude

/-!
# lazebnik_ustimenko_lambda_graph

Topic: graphs   Node: 8ac5dbdc68fb

Provenance: formalization of a published result. Source: arXiv:2612.15984 (Proof of the girth conjecture for D(k,q) in characteristic 2), Section 2, definition of Lambda_{k,q} (isomorphic to D(k,q)); here over an arbitrary field F instead of only F_q.

The bipartite graph Lambda_{k,F} (the model of the graph D(k,q) used in arXiv:2612.15984, Section 2, with F the field of q elements). Takes, in this order, a type F with a `Field F` instance and k : ℕ, and returns a `SimpleGraph` on the sum type `{l : Fin (k + 1) → F // l 1 = l 2} ⊕ {r : Fin (k + 1) → F // r 1 = 0}`: left vertices `Sum.inl l` are vectors l = (l_0, ..., l_k) with l_1 = l_2, right vertices `Sum.inr r` are vectors r = (r_0, ..., r_k) with r_1 = 0. It is `SimpleGraph.fromRel` of the relation that relates x to y exactly when x = Sum.inl l and y = Sum.inr r for a left vector l and a right vector r such that for every index i : Fin (k + 1) with 2 ≤ i: l_i + r_i = r_0 * l_{i-2} if i % 4 = 2 or i % 4 = 3, and l_i + r_i = l_0 * r_{i-2} otherwise (i % 4 = 0 or 1). So two vertices are adjacent iff one is a left vertex l, the other a right vertex r, and these k - 1 equations hold; there are no edges inside a side.
-/

def lazebnik_ustimenko_lambda_graph (F : Type*) [Field F] (k : ℕ) : SimpleGraph ({l : Fin (k + 1) → F // l 1 = l 2} ⊕ {r : Fin (k + 1) → F // r 1 = 0}) := SimpleGraph.fromRel (fun x y => ∃ (l : {l : Fin (k + 1) → F // l 1 = l 2}) (r : {r : Fin (k + 1) → F // r 1 = 0}), x = Sum.inl l ∧ y = Sum.inr r ∧ ∀ i : Fin (k + 1), 2 ≤ i.val → l.1 i + r.1 i = if i.val % 4 = 2 ∨ i.val % 4 = 3 then r.1 0 * l.1 ⟨i.val - 2, by omega⟩ else l.1 0 * r.1 ⟨i.val - 2, by omega⟩)
