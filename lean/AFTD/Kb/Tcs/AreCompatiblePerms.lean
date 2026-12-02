import AFTD.Prelude
import AFTD.Kb.Physics.InstDecidableRelPathGraph

/-!
# are_compatible_perms

Topic: combinatorics   Node: a841b9b937c9

Provenance: formalization of a published result. Source: arXiv:2611.40762 Definition 2.5

Two permutations π and σ in the symmetric group S_n are compatible if the sum of their path adjacency matrices over the field with two elements has rank n (for even n) or rank n - 1 (for odd n).
-/

/-- Two permutations of Fin n are compatible if their path adjacency matrix sum over F_2 has full rank (even n) or rank n - 1 (odd n). -/
def are_compatible_perms (n : ℕ) (π σ : Equiv.Perm (Fin n)) : Prop :=
  haveI : DecidableRel ((SimpleGraph.pathGraph n).comap π.symm).Adj :=
    inferInstanceAs (DecidableRel ((SimpleGraph.pathGraph n).comap π.symm).Adj)
  haveI : DecidableRel ((SimpleGraph.pathGraph n).comap σ.symm).Adj :=
    inferInstanceAs (DecidableRel ((SimpleGraph.pathGraph n).comap σ.symm).Adj)
  Matrix.rank (((SimpleGraph.pathGraph n).comap π.symm).adjMatrix (ZMod 2) +
    ((SimpleGraph.pathGraph n).comap σ.symm).adjMatrix (ZMod 2)) =
    if Even n then n else n - 1
