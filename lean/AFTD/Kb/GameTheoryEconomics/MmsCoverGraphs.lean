import AFTD.Prelude

/-!
# mms_cover_graphs

Topic: fair_division   Node: 8206fbd06648

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

A finite family of graphs on a common vertex set, one per agent. For each agent vertices carry one of n class labels and its edges join equal labels. Loops are allowed. Every coloring gives some agent both ends of one of its edges. Nevertheless, selecting one class per agent admits a disjoint vertex cover for those selected subgraphs, by assigning each vertex to one agent.
-/

def mms_cover_graphs (n : ℕ) : Prop := ∃ (V : Type) (_ : Finite V) (a : V → Fin n → Fin n) (E : Fin n → V → V → Prop),
    (∀ i u v, E i u v → a u i = a v i ∧ E i v u) ∧
    (∀ f : V → Fin n, ∃ i u v, f u = i ∧ f v = i ∧ E i u v) ∧
    ∀ g : Fin n → Fin n, ∃ h : V → Fin n,
      ∀ i u v, E i u v → a u i = g i → h u = i ∨ h v = i
