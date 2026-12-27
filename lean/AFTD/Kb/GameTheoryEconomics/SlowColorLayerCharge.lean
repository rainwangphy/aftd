import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# slow_color_layer_charge

Topic: combinatorial_games   Node: 09b7109cb48b

Provenance: helper lemma. Reduction for sum_color_cost_degenerate_sharp, OP-4562, Hexagon 2612.07336v1 Question 7.1.

Let B be marked independent-layer vertices, U and J disjoint sets of core vertices, L a subset of B blocked by neighbors in J. If each vertex of B has at most d neighbors in U union J, each member of U sees at least m members of B and each member of J sees fewer than m, then m times the combined sizes of U and L is at most d times the size of B minus L plus (m−1)(m+d−1) times the size of J, for positive m.
-/

open Finset in
theorem slow_color_layer_charge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B U J L : Finset V) (d m : ℕ)
    (hm : 0 < m) (hL : L ⊆ B) (hdj : Disjoint U J)
    (hU : ∀ u ∈ U, m ≤ (B.filter (G.Adj u)).card)
    (hJ : ∀ u ∈ J, (B.filter (G.Adj u)).card < m)
    (hblock : ∀ v ∈ L, ∃ u ∈ J, G.Adj u v)
    (hdeg : ∀ v ∈ B, ((U ∪ J).filter fun u => G.Adj u v).card ≤ d) :
    m * (U.card + L.card) ≤ d * (B \ L).card + (m - 1) * (m + d - 1) * J.card := by
  have lo : m * U.card ≤ ∑ u ∈ U, (B.filter (G.Adj u)).card := by
    simpa [mul_comm] using sum_le_sum hU
  have upper : (∑ u ∈ J, (B.filter (G.Adj u)).card) ≤ (m-1)*J.card := by
    have h := sum_le_sum (s := J) (f := fun u => (B.filter (G.Adj u)).card)
      (g := fun _ => m-1) (fun u hu => Nat.le_sub_one_of_lt (hJ u hu))
    simpa [mul_comm] using h
  have total : (∑ u ∈ U ∪ J, (B.filter (G.Adj u)).card) ≤ d * B.card := by
    change (∑ u ∈ U ∪ J, (B.bipartiteAbove G.Adj u).card) ≤ _
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    simpa [mul_comm, bipartiteBelow] using
      (sum_le_sum (s := B) (f := fun v => ((U ∪ J).filter fun u => G.Adj u v).card)
        (g := fun _ => d) hdeg)
  have blocks : L.card ≤ ∑ u ∈ J, (B.filter (G.Adj u)).card := by
    apply le_trans _ (card_biUnion_le (s := J) (t := fun u => B.filter (G.Adj u)))
    apply card_le_card
    intro v hv
    obtain ⟨u,hu,ha⟩ := hblock v hv
    exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hL hv,ha⟩⟩
  rw [sum_union hdj] at total
  have count := card_sdiff_add_card_eq_card hL
  have cap := Nat.mul_le_mul_left (m+d-1) (blocks.trans upper)
  have e : m + d - 1 + 1 = m + d := by omega
  nlinarith only [total, lo, blocks, cap, congrArg (d * ·) count, congrArg (· * L.card) e]
