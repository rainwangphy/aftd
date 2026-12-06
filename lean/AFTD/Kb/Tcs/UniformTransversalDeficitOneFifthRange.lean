import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalExponentialRowBound
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# uniform_transversal_deficit_one_fifth_range

Topic: combinatorics   Node: 9b4b7819f22a

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

The conjectured weight lower bound holds for every indexed uniform family in which five times the transversal number is at most the number of rows.
-/

open Finset in
theorem uniform_transversal_deficit_one_fifth_range {V : Type*} [Fintype V] [DecidableEq V] (m s : ℕ) (hs : 0 < s) (A : Fin m → Finset V) (hu : ∀ i,(A i).card=s)
    (small : 5*finset_transversal_number (univ.image A) ≤ m) :
    (1-Real.exp (-1))^(m-finset_transversal_number (univ.image A))  ≤  uniform_minimal_transversal_weight s (univ.image A) := by
  exact TransversalBernoulli.small_transversal m s hs A hu small
