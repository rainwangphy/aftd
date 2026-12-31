import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphMultiRadioNumber
import AFTD.Kb.Tcs.RadioCycleSlopeGap
import AFTD.Kb.Tcs.RadioCycleSweepUpper

/-!
# multi_radio_cycle_eventual_upper

Topic: graphs   Node: 78b6affde15b

Provenance: formalization of a published result. Source: Olivier Togni, On Multi-label radio Labelings of Graphs, arXiv:2610.25863, Conjecture 2, p. 13.

For every pair of positive integers k and m, there is a natural number n₀ such that for every n at least n₀, the (m,k)-radio number of the n-vertex cycle is at most m times the ceiling of (k+1)²/2. This number is the minimum span (largest label minus smallest) when each vertex has m distinct natural labels, with the absolute difference between labels of distinct vertex-label pairs at least k+1 minus their vertices' graph distance. This includes two different labels on the same vertex.
-/

theorem multi_radio_cycle_eventual_upper :
    ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      simple_graph_multi_radio_number (SimpleGraph.cycleGraph n) m k ≤
        ((k + 1) ^ 2 + 1) / 2 * m := by
  intro k m hk _
  let Q := ((k+1)^2+1)/2
  let d := k+(k+1)%2
  have gap : ∀ h : ℕ, 1 ≤ h → h ≤ k →
      k + 1 ≤ d * h % Q + h ∧ d * h % Q + (k+1) ≤ Q + h :=
    radio_cycle_slope_gap k hk
  have big : k+1 ≤ Q := by
    obtain ⟨l,r⟩ := gap 1 le_rfl hk
    omega
  refine ⟨(Q-1)*(Q*m+1)*k+2*k,?_⟩
  intro n hn
  apply radio_cycle_sweep_upper hk big gap
  have h : (Q-d*n%Q)%Q ≤ Q-1 := by
    have := Nat.mod_lt (Q-d*n%Q) (show 0 < Q by omega)
    omega
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right k
    (Nat.mul_le_mul_right (Q*m+1) h)) (2*k)) hn
