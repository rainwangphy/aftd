import AFTD.Prelude
import AFTD.Kb.Tcs.StBinaryCycleGain
import AFTD.Kb.Tcs.StBinaryChoice

/-!
# st_binary_interlace_gain

Topic: graphs   Node: 0c5e8662c658

Provenance: original. Related work: IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md. Compare arXiv:0903.4405 and arXiv:1607.04233 for the general relation between interlacement and circuit partitions. Experiment 103743.

Let G be a finite simple graph, x and y distinct vertices, and P a simple walk from x to y. Fix a natural k and k+1 pairwise distinct vertices g(0),...,g(k) outside P. Number P from 0 through its length. At consecutive positions b,b+1 require contacts to g(k),g(0) respectively. For each i from 0 to k−1 and Boolean a take a natural number p(i,a). There are two options for i. Write t=b+1+p(i,a). For a=false the vertices at t,t+1 are adjacent to g(i),g(i+1) respectively. For a=true they are adjacent to g(i+1),g(i) respectively. For every simultaneous choice of one Boolean per i all 2(k+1) indicated positions including b,b+1 are pairwise distinct and at most the length of P. There is no disjointness assumption between the two alternatives at the same i. Form the symmetric k by k matrix over ZMod 2 with diagonal 1 and for i<j entry the parity of the number of Boolean pairs (a,c) with p(j,c)<p(i,a). Assume its determinant is nonzero. Then there exists a simple walk Q in G from x to y with strictly more edges than P and containing every vertex of P.
-/

open STBinary SimpleGraph SimpleGraph.Walk

theorem st_binary_interlace_gain {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath)
    (g : Fin (k+1) → V) (inj : Function.Injective g)
    (fresh : ∀ i, g i ∉ P.support)
    (b : ℕ) (p : Fin k → Bool → ℕ)
    (det : (interlace p).det ≠ 0)
    (sep : ∀ r, Function.Injective (port b p r))
    (sub : ∀ r z, port b p r z ≤ P.length)
    (adj : ∀ r z, G.Adj (P.getVert (port b p r z)) (g (lab z))) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length ∧ ∀ u ∈ P.support, u ∈ Q.support := by
  obtain ⟨r,nonsing⟩ := (st_binary_choice p).2 det
  exact st_binary_cycle_gain xy P hp g inj fresh b p r nonsing (sep r) (sub r) (adj r)
