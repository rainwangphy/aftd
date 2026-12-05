import AFTD.Prelude
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# poisson_leaf_core_objective

Topic: combinatorics   Node: bc3ff353c49b

Provenance: helper lemma. Proposed bounded-core reduction for the arbitrary deficits in arXiv:2612.00371v1, Conjecture 8.2, generalizing the leaf formula in the proof of Theorem 7.11.

After independently marking each leaf color visible to the core with probability 1−exp(−1/s), take the expected weight of the outside core lists missed by the marks.
-/

namespace TransversalLeaf
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
def visible (F : Finset (Finset V)) (B : Finset V) := B ∩ F.biUnion id
def residual (F : Finset (Finset V)) (B Q : Finset V) :=
  (F.filter (fun E => Disjoint E Q)).image (fun E => E \ B)
noncomputable def value (s : ℕ) (F : Finset (Finset V)) (B Q : Finset V) :=
  uniform_minimal_transversal_weight s (residual F B Q)
noncomputable def marking (s : ℕ) (K : Finset V) (g : Finset V → ℝ) : ℝ :=
  let u := Real.exp (-(1/(s:ℝ)))
  ∑ Q ∈ K.powerset, (1-u)^Q.card * u^(K.card-Q.card) * g Q
end TransversalLeaf
open Finset TransversalLeaf

noncomputable def poisson_leaf_core_objective {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (F : Finset (Finset V)) (B : Finset V) : ℝ := TransversalLeaf.marking s (TransversalLeaf.visible F B) (TransversalLeaf.value s F B)
