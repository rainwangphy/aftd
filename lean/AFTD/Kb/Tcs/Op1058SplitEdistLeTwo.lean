import AFTD.Prelude
import AFTD.Kb.Tcs.Op1058Split

/-!
# op1058_split_edist_le_two

Topic: graphs   Node: 215caa9140e2

Provenance: helper lemma. Proof of the counterexample to OP-1058, arXiv:2611.03956 Question 1.1.

All distances in the ordered-pair split graph are at most two.
-/

theorem op1058_split_edist_le_two (x y : (Fin 128 × Fin 128) ⊕ (Fin 128 × Fin 16384)) :
    op1058_split.edist x y ≤ 2 := by
  have hh (a b : Fin 128 × Fin 128) :
      op1058_split.edist (.inl a) (.inl b) ≤ 1 := by
    rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
    exact (ne_or_eq a b).imp id (congrArg Sum.inl)
  have hl (a : Fin 128 × Fin 128) (b : Fin 128 × Fin 16384)
      (h : b.1 = a.1 ∨ b.1 = a.2) :
      op1058_split.edist (.inl a) (.inr b) ≤ 1 :=
    SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (.inl h)
  have step (a b c : (Fin 128 × Fin 128) ⊕ (Fin 128 × Fin 16384))
      (h : op1058_split.edist a b ≤ 1) (h' : op1058_split.edist b c ≤ 1) :
      op1058_split.edist a c ≤ 2 :=
    SimpleGraph.edist_triangle.trans ((add_le_add h h').trans (by norm_num))
  have hc (a : Fin 128 × Fin 128) (b : Fin 128 × Fin 16384) :
      op1058_split.edist (.inl a) (.inr b) ≤ 2 :=
    step _ _ _ (hh a (b.1, b.1)) (hl _ b (.inl rfl))
  rcases x with a | a <;> rcases y with b | b
  · exact (hh a b).trans (by norm_num)
  · exact hc a b
  · rw [SimpleGraph.edist_comm]
    exact hc b a
  · refine step _ (.inl (a.1, b.1)) _ ?_ (hl _ b (.inr rfl))
    rw [SimpleGraph.edist_comm]
    exact hl _ a (.inl rfl)
