import AFTD.Prelude
import AFTD.Kb.Tcs.IsKIndep
import AFTD.Kb.Tcs.KIndepNum

/-!
# card_le_k_indep_num

Topic: graphs   Node: 3ac72c8d6784

Provenance: helper lemma. arXiv:2612.41282, Section 1

Every k-independent finite vertex subset s of a finite graph G has cardinality at most the k-independence number α_k(G).
-/

/-- Every k-independent finite vertex subset has cardinality at most the k-independence number. -/
theorem card_le_k_indep_num {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (s : Finset V) (hs : is_k_indep G k (s : Set V)) :
    s.card ≤ k_indep_num G k := by
  unfold k_indep_num
  apply Finset.le_sup
  simp [hs]
