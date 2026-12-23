import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEqualMarginalLottery

/-!
# ordinal_ef1_pair_lottery

Topic: fair_division   Node: e4c6172478ff

Provenance: helper lemma. OP-4259, IN-2620. The lottery variant proposed here uses the owner-change distance of arXiv:2612.18859 §2. Theorem 3 there studies repairs of deterministic allocations. Here both laws are prescribed and each pair of rankings can have its own coupling.

A probability law on assignments of all m goods to two owners is valid for a ranking if every good has probability one half for each owner and every positive-mass assignment gives the two goods at each consecutive rank pair to distinct owners. Positions start at zero and a pair consists of positions 2i and 2i+1.
-/

def ordinal_ef1_pair_lottery {m : ℕ} (π : Equiv.Perm (Fin m))
    (p : (Fin m → Fin 2) → ℝ) : Prop :=
  p ∈ stdSimplex ℝ _ ∧ is_equal_marginal_lottery p ∧
    ∀ a, 0 < p a → ∀ i : ℕ, ∀ hi : 2*i+1 < m,
      a (π ⟨2*i,by omega⟩) ≠ a (π ⟨2*i+1,hi⟩)
