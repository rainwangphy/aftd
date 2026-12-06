import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalDistinguishedRowCoverageBound
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.FinsetTransversalNumber

/-!
# uniform_transversal_weight_deficit_tau_one

Topic: combinatorics   Node: 06611bdf400f

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

The conjectured deficit weight inequality holds for every indexed uniform family of transversal number one.
-/

open Finset in
theorem uniform_transversal_weight_deficit_tau_one {V : Type*} [Fintype V] [DecidableEq V] (m s : ℕ) (hm : 0 < m) (hs : 0 < s) (A : Fin m → Finset V) (hu : ∀ i,(A i).card=s)
    (ht : finset_transversal_number (univ.image A)=1) :
    (1-Real.exp (-1))^(m-finset_transversal_number (univ.image A)) ≤ uniform_minimal_transversal_weight s (univ.image A) := by
  exact TransversalBernoulli.tau_one m s hm hs A hu ht
