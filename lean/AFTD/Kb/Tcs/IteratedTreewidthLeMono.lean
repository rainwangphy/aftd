import AFTD.Prelude
import AFTD.Kb.Tcs.IteratedTreewidthLe

/-!
# iterated_treewidth_le_mono

Topic: graphs   Node: bd50777f3cec

Provenance: helper lemma. arXiv:2612.04784 Section 1.1 -- Iterated Treewidth

The predicate iterated_treewidth_le G k S is monotonic in k: if k ≤ m and S has iterated treewidth at most k, then S has iterated treewidth at most m.
-/

lemma iterated_treewidth_le_mono_succ {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    ∀ (S : Finset V), iterated_treewidth_le G k S → iterated_treewidth_le G (k + 1) S := by
  induction k with
  | zero =>
    intro S h
    unfold iterated_treewidth_le
    exact Or.inl h
  | succ k ih =>
    intro S h
    unfold iterated_treewidth_le at h ⊢
    rcases h with h_clique | ⟨N, T, bag, hT, hsub, hedge, hvert, hconn, hbags⟩
    · exact Or.inl h_clique
    · right
      refine ⟨N, T, bag, hT, hsub, hedge, hvert, hconn, fun t => ih (bag t) (hbags t)⟩

/-- Monotonicity of iterated_treewidth_le in the treewidth bound k. -/
theorem iterated_treewidth_le_mono {V : Type*} (G : SimpleGraph V) {k m : ℕ} (hkm : k ≤ m)
    (S : Finset V) (h : iterated_treewidth_le G k S) : iterated_treewidth_le G m S := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact iterated_treewidth_le_mono_succ G _ S ih
