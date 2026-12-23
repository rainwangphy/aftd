import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRule

/-!
# ordinal_ef1_batch_recourse

Topic: fair_division   Node: e9cd1e55b855

Provenance: helper lemma. OP-4259, IN-2620. The lottery variant proposed here uses the owner-change distance of arXiv:2612.18859 §2. Theorem 3 there studies repairs of deterministic allocations. Here both laws are prescribed and each pair of rankings can have its own coupling.

For h edits and m goods, the infimum of the worst expected number of changed owners achievable by a rule, with separate optimal couplings for each neighboring pair. The rule must be chosen before the pair is known.
-/

noncomputable def ordinal_ef1_batch_recourse (h m : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ μ : Equiv.Perm (Fin m) → (Fin m → Fin 2) → ℝ,
    ordinal_ef1_batch_rule h r μ}
