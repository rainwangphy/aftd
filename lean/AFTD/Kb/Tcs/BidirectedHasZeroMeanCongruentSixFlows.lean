import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedIncidence
import AFTD.Kb.Tcs.BidirectedMultigraph

/-!
# bidirected_has_zero_mean_congruent_six_flows

Topic: graphs   Node: 26014b2c518c

Provenance: original. Related work: OP-3587

A bidirected multigraph admits a family of zero-mean congruent six-flows if there exist m ≥ 1 integer edge vectors g_1, ..., g_m with zero divergence at every vertex, 1 ≤ |g_i(e)| ≤ 5 for all i and e, g_i(e) ≡ g_1(e) mod 6 for all i and e, and sum_i g_i(e) = 0 for every edge e.
-/

/-- Existence of a finite family of congruent bounded integer flows summing to zero on every edge. -/
def bidirected_has_zero_mean_congruent_six_flows {V E : Type*} [Fintype E] [DecidableEq V]
    (G : BidirectedMultigraph V E) : Prop :=
  ∃ (m : ℕ) (hm : 0 < m) (g : Fin m → E → ℤ),
    (∀ i v, ∑ e, bidirected_incidence G e v * g i e = 0) ∧
    (∀ i e, 1 ≤ |g i e| ∧ |g i e| ≤ 5) ∧
    (∀ i e, (6 : ℤ) ∣ g i e - g ⟨0, hm⟩ e) ∧
    (∀ e, ∑ i, g i e = 0)
