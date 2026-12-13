import AFTD.Prelude

/-!
# heap_branch_path_graph

Topic: graphs   Node: 1811a0c06f94

Provenance: helper lemma. Helper encoding serving OP-3543: the trees obtained from a D-edge path by attaching complete or truncated (Δ-1)-ary trees; the heap numbering is a local design choice.

With D b : ℕ explicit, s : ℕ implicit, and site size : Fin s → ℕ, the simple graph on the vertex type Fin (D + 1) ⊕ ((i : Fin s) × Fin (size i)) given by SimpleGraph.fromRel of the following relation r x y: r (inl j) (inl k) iff j + 1 = k; r (inl j) (inr ⟨i, m⟩) iff site i = j and m = 0; r (inr ⟨i, m⟩) (inr ⟨i', m'⟩) iff i = i', 0 < m' and (m' - 1) / b = m (natural division); r (inr _) (inl _) is False. In words: a path 0, 1, ..., D, and for each i : Fin s a branch with size i vertices numbered 0, ..., size i - 1 in heap order (vertex m ≥ 1 is a child of vertex (m - 1) / b), whose vertex 0 is joined to the path vertex site i. When size i = 1 + b + ... + b^h the branch is the complete b-ary tree of height h.
-/

/-- A path on D + 1 vertices with heap-numbered b-ary branches hung at prescribed path vertices. -/
def heap_branch_path_graph (D b : ℕ) {s : ℕ} (site size : Fin s → ℕ) : SimpleGraph (Fin (D + 1) ⊕ ((i : Fin s) × Fin (size i))) := SimpleGraph.fromRel fun x y => match x, y with | Sum.inl j, Sum.inl k => j.val + 1 = k.val | Sum.inl j, Sum.inr p => site p.1 = j.val ∧ p.2.val = 0 | Sum.inr p, Sum.inr q => p.1 = q.1 ∧ 0 < q.2.val ∧ (q.2.val - 1) / b = p.2.val | Sum.inr _, Sum.inl _ => False
