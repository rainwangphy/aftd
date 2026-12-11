import AFTD.Prelude

/-!
# clique_net_internal_gain

Topic: graphs   Node: f22bb535f4ce

Provenance: helper lemma. arXiv:2612.14509 Lemma 1

For natural numbers $q$, $t$, and $h$ with $h \ge 1$, the net internal gain identity $q(t + h - 1) - q(h - 1) = qt$ holds in the form $q(h - 1) + qt = q(t + h - 1)$.
-/

/-- Algebraic identity for the net internal edge gain in clique rounding. -/
lemma clique_net_internal_gain (q t h : ℕ) (hh : 1 ≤ h) :
    q * (h - 1) + q * t = q * (t + h - 1) := by
  rw [← mul_add]
  congr 1
  omega
