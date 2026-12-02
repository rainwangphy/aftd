import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidHiddenAnchoredMonochromeAdaptiveLower
import AFTD.Kb.Tcs.MatroidHiddenAnchoredMonochromeAdaptiveUpper
import AFTD.Kb.Tcs.MatroidIndepQueryTreeEval
import AFTD.Kb.Tcs.MatroidIndepQueryTree
import AFTD.Kb.Tcs.MatroidIndepQueryTreeDepth

/-!
# matroid_hidden_anchored_monochrome_adaptive_complexity

Topic: algorithms   Node: 03a22890d9f7

Provenance: helper lemma. Supplied-anchor hidden-class coverage restriction of OP-1998 (arXiv:2611.23624); exact adaptive and nonadaptive comparison in experiment 46057.

Let k≥2 labels have named anchors and let t≥1 additional rows all have one common unknown label, except that at most one row may be unlabeled. For a queried set Q, the binary answer is true precisely when at most one label has both its anchor and every row assigned to it in Q. There is a deterministic query tree of depth at most t+⌊(k−1)/2⌋ that accepts exactly the inputs with no unlabeled row for every possible label and optional hole, and every deterministic tree satisfying that same correctness requirement for such an oracle family has depth at least t+⌊(k−1)/2⌋.
-/

open Finset

theorem matroid_hidden_anchored_monochrome_adaptive_complexity (k t : ℕ) (hk : 2≤k) (ht : 0<t) :
    (∃ T : MatroidIndepQueryTree (Fin k ⊕ Fin t), T.depth ≤ t+(k-1)/2 ∧
      ∀ (c : Fin k) (h : Option (Fin t)) (o : Finset (Fin k ⊕ Fin t) → Bool),
      (∀ Q, o Q=true ↔ (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
        (a=c → ∀ i : Fin t, some i ≠ h → Sum.inr i ∈ Q)).card ≤ 1) →
      (T.eval o=true ↔ h=none)) ∧
    (∀
    (T : MatroidIndepQueryTree (Fin k ⊕ Fin t))
    (o : Fin k → Option (Fin t) → Finset (Fin k ⊕ Fin t) → Bool)
    (raw : ∀ c h Q, o c h Q=true ↔
      (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
        (a=c → ∀ i : Fin t, some i ≠ h → Sum.inr i ∈ Q)).card ≤ 1)
    (correct : ∀ c h, T.eval (o c h)=true ↔ h=none),
    t+(k-1)/2 ≤ T.depth) := by
  constructor
  · exact matroid_hidden_anchored_monochrome_adaptive_upper k t hk ht
  · intro T o raw correct
    exact matroid_hidden_anchored_monochrome_adaptive_lower k t hk ht T o raw correct
