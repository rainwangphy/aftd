import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# balanced_chain_light_starts

Topic: combinatorics   Node: df3264bf6446

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

If G has at most r+1 members in every ball of radius r and |F|(r+1) ≤ |G|K, at least half the members of G have at most 2K neighbors in F at distance at most r, in the maximum of the sizes of the directed differences.
-/

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_light_starts {α : Type} [DecidableEq α]
    (F G : Finset (Finset α)) (r K : ℕ)
    (cap : ∀ B : Finset α, (G.filter (fun X => (X \ B).card ≤ r ∧ (B \ X).card ≤ r)).card ≤ r+1)
    (few : F.card * (r+1) ≤ G.card*K) :
    (G.filter (fun X => (F.filter (fun B => (X \ B).card ≤ r ∧
      (B \ X).card ≤ r)).card ≤ 2*K)).card * 2 ≥ G.card := by
  let c (X : Finset α) := (F.filter (fun B => (X \ B).card ≤ r ∧ (B \ X).card ≤ r)).card
  let T := G.filter (fun X => c X ≤ 2*K)
  let W := G.filter (fun X => ¬ c X ≤ 2*K)
  have parts : T.card + W.card = G.card :=
    card_filter_add_card_filter_not (s := G) (fun X => c X ≤ 2*K)
  have bound : W.card * (2*K+1) ≤ G.card * K := by
    calc
      _ = ∑ _X ∈ W, (2*K+1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ X ∈ W, c X := by
        apply sum_le_sum
        intro X hX
        exact Nat.lt_of_not_ge (mem_filter.mp hX).2
      _ ≤ ∑ X ∈ G, c X :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
      _ = ∑ B ∈ F, (G.filter (fun X => (X \ B).card ≤ r ∧ (B \ X).card ≤ r)).card := by
        simp only [c, card_filter]
        rw [sum_comm]
      _ ≤ ∑ _B ∈ F, (r+1) := sum_le_sum (fun B _ => cap B)
      _ = F.card * (r+1) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := few
  change T.card * 2 ≥ G.card
  by_contra! h
  have large : G.card ≤ W.card*2 := by omega
  have wp : 0 < W.card := by omega
  have m := Nat.mul_le_mul_right K large
  nlinarith only [bound, wp, m]
