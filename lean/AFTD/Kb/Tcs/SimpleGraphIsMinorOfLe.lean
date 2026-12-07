import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsMinor

/-!
# simple_graph_is_minor_of_le

Topic: graphs   Node: 9947cfaac6b7

Provenance: helper lemma. arXiv:2612.04223, Appendix A

If H is a minor of a simple graph G_1, and G_1 is a subgraph of G_2 on the same vertex type, then H is also a minor of G_2.
-/

/-- Minor containment is monotone under graph inclusion. -/
theorem simple_graph_is_minor_of_le {U V : Type*} (H : SimpleGraph U) {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (hminor : simple_graph_is_minor H G₁) : simple_graph_is_minor H G₂ := by
  obtain ⟨B, hconn, hdisj, hadj⟩ := hminor
  refine ⟨B, fun u => (hconn u).mono (fun _ _ h => hle h), hdisj, fun u v huv => ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hadj u v huv
  exact ⟨x, hx, y, hy, hle hxy⟩
