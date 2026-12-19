import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutThreeTerminalCoreWithBridgedGadgets

/-!
# rooted_exterior_chain

Topic: graphs   Node: c51c8fd97b96

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

The predicate rooted_exterior_chain a l R selects concrete representatives of two families of rooted graphs. E₁ is a point, E₂ an edge, E₃ a three-vertex star centered at its port, and Eₜ for t ≥ 4 is a t-cycle with a designated port. In family I join E_b and E_{a+1−b} at their ports by l edges in a path, for 1 ≤ b ≤ floor((a+1)/2), rooting at the port of E_b. The first disjunct handles b = 1. In family II require l ≥ 1, take 3 ≤ k ≤ a and join a vertex of a k-cycle to the port of E_{a+2−k} by a path of l−1 edges, rooting at cycle distance floor(k/2) from the joining vertex. Each path has fresh interior and a path of length zero identifies the ports. Both families are built starting at the far end.
-/

open CycleCut1491.Word in
def rooted_exterior_chain (a l : ℕ) (R : CycleCut1491.Word.RootedGraph) : Prop :=
  (∃ ha : 2 ≤ a, R = ThreeArm1491.arm a ha l) ∨
  (∃ (b : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ a+1-b), b ≤ (a+1)/2 ∧
    R = close (ThreeArm1491.arm (a+1-b) hc l) b hb) ∨
  (1 ≤ l ∧ ∃ (k : ℕ) (hk : 3 ≤ k) (hd : 2 ≤ a+2-k), k ≤ a ∧
    R = extend (ThreeArm1491.arm (a+2-k) hd (l-1)) ⟨k, by omega⟩)
