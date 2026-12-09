import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow

/-!
# bidirected_modular_flow_has_bounded_lift

Topic: graphs   Node: ec08c946ef16

Provenance: original. Related work: AFTD OP-3190 and OP-3234. Chen and Fan, Bidirected trails and integral flows on bidirected graphs, Theorems 1.2–1.3, https://doi.org/10.1016/j.disc.2026.115148. Echeverría and Henderschedt, Appendix A, https://arxiv.org/html/2612.06685v1.

For arbitrary types V and E with E finite and V having decidable equality, take separate endpoint maps src,tgt:E→V and Boolean end-direction maps srcOut,tgtOut:E→Bool (true means outward). For any natural q and B and integer edge assignment f, the proposition means there exists an integer assignment φ on E with bidirected_multigraph_net_flow zero at every vertex and, on each edge e, 1≤|φ(e)|≤B and q divides φ(e)−f(e) as integers. This predicate imposes no independent restriction on the inputs q, B or f.
-/

def bidirected_modular_flow_has_bounded_lift {V E : Type*} [Fintype E] [DecidableEq V] (src tgt : E → V) (srcOut tgtOut : E → Bool) (q B : ℕ) (f : E → ℤ) : Prop := ∃ φ : E → ℤ, (∀ v, bidirected_multigraph_net_flow src tgt srcOut tgtOut φ v = 0) ∧ ∀ e, 1 ≤ |φ e| ∧ |φ e| ≤ (B : ℤ) ∧ (q : ℤ) ∣ φ e - f e
