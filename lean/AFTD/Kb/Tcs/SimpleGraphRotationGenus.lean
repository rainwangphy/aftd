import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphRotationFaceCount

/-!
# simple_graph_rotation_genus

Topic: combinatorics   Node: ce384c72481e

Provenance: formalization of a published result. Source: J. L. Gross and T. W. Tucker, Topological Graph Theory, 1987

For a finite simple graph G and a dart permutation σ defining a rotation system, its genus is Int.toNat ((2 - |V| + |E| - F) / 2) where F is the number of face cycles.
-/

open Classical in
/-- The genus of an orientable cellular embedding given by a rotation system. -/
noncomputable def simple_graph_rotation_genus {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Equiv.Perm G.Dart) : ℕ :=
  Int.toNat ((2 - (Fintype.card V : ℤ) + (G.edgeFinset.card : ℤ) -
    (simple_graph_rotation_face_count G σ : ℤ)) / 2)
