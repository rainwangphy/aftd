import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile

/-!
# cake_secretive_query_certificate

Topic: fair_division   Node: 7e3e0568346a

Provenance: helper lemma. OP-4191, IN-2663, session 6. Experiments 76259, 76264. Compare Theorem 5 in https://arxiv.org/abs/1811.10859 on approximation with fragmented shares and https://arxiv.org/abs/2311.02075 for four-agent connected approximation. Uses the exact real secretive partition step in cake_secretive_field_partition. No polynomial running time is claimed.

The predicate passes the set P of profiles compatible with a transcript down the tree, conjoining each required reply including a missing answer. At a leaf the returned marks must form n+1 consecutive intervals covering the cake. For each possible removal s, there must be a single assignment f of the n known agents to distinct remaining intervals that works simultaneously on every compatible cake profile. Each agent values every interval at most its own value plus 4/m. Agents whose measure equals that of the designated agent a must not envy any interval. The protocol leaf's owner map is ignored, since the assignment depends on the interval taken by a guest.
-/

def cake_secretive_query_certificate {n : ℕ} (a : Fin n) (m : ℕ) :
    RwCakeProtocol n → ((Fin n → MeasureTheory.Measure ℝ) → Prop) → Prop
  | .leaf k t _, P =>
    ∀ s : Fin (n+1), ∃ f : Fin n → Fin (n+1), ∀ μ, is_cake_profile μ → P μ →
      k = n+1 ∧ t 0 = 0 ∧ t (n+1) = 1 ∧ (∀ j < n+1, t j ≤ t (j+1)) ∧
      Function.Injective f ∧ (∀ i, f i ≠ s) ∧
      ∀ (i : Fin n) (j : Fin (n+1)),
        let value := fun r : Fin (n+1) => (μ i).real (Set.Icc (t r) (t (r.val+1)))
        value j ≤ value (f i) + 4/(m:ℝ) ∧ (μ i = μ a → value j ≤ value (f i))
  | .eval i x y next, P =>
    ∀ r, cake_secretive_query_certificate a m (next r)
      (fun μ => P μ ∧ (μ i).real (Set.Icc x y) = r)
  | .cut i x v next, P =>
    (∀ y, cake_secretive_query_certificate a m (next (some y))
      (fun μ => P μ ∧ x ≤ y ∧ y ≤ 1 ∧ (μ i).real (Set.Icc x y) = v)) ∧
    cake_secretive_query_certificate a m (next none)
      (fun μ => P μ ∧ ∀ y, x ≤ y → y ≤ 1 → (μ i).real (Set.Icc x y) ≠ v)
