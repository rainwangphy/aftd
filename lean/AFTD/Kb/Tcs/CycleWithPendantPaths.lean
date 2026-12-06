import AFTD.Prelude

/-!
# cycle_with_pendant_paths

Topic: graphs   Node: 21c8495527f7

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

Attach path i with L(i) new vertices at cycle vertex r(i), allowing roots to repeat and lengths to vanish. The core is the right summand and the left summand records the arm and its zero-based depth.
-/

def cycle_with_pendant_paths (g k : ℕ) (L : Fin k → ℕ) (r : Fin k → Fin g) : SimpleGraph ((Σ i, Fin (L i)) ⊕ Fin g) where
  Adj
    | .inl i, .inl j => i.1 = j.1 ∧ (i.2.val+1=j.2.val ∨ j.2.val+1=i.2.val)
    | .inl i, .inr v => i.2.val=0 ∧ v=r i.1
    | .inr v, .inl i => i.2.val=0 ∧ v=r i.1
    | .inr u, .inr v => (SimpleGraph.cycleGraph g).Adj u v
  symm := ⟨by
    rintro (i|u) (j|v) h
    · exact ⟨h.1.symm,h.2.symm⟩
    · exact h
    · exact h
    · exact (SimpleGraph.cycleGraph g).adj_symm h⟩
  loopless := ⟨by
    rintro (i|v)
    · change ¬ (_ ∧ (i.2.val+1=i.2.val ∨ i.2.val+1=i.2.val))
      omega
    · exact (SimpleGraph.cycleGraph g).loopless.irrefl v⟩
