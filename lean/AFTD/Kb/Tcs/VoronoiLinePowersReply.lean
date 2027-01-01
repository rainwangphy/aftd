import AFTD.Prelude
import AFTD.Kb.Tcs.VoronoiLineReplyScore
import AFTD.Kb.Tcs.VoronoiLineUnchangedRanks
import AFTD.Kb.Tcs.VoronoiLineGroupReply
import AFTD.Kb.Tcs.VoronoiLineSelect

/-!
# voronoi_line_powers_reply

Topic: combinatorics   Node: 215ddbda80a5

Provenance: helper lemma. Exact worst-case scores in the one-round discrete Voronoi game on a line, v1.0 (https://joshuawicoff.com/voronoi-game-line/Voronoi-Line-v1.0.pdf), submitted by @jowicoff in rainwangphy/aftd-platform issue #9, Theorem 1, lower-bound construction for l ≤ k+1, with a lower bound on the available voters in place of Euclidean division.

Let n, k, l, a and b be natural numbers with l ≤ k+1 and (k+1)a+b+k ≤ n. Against any k real sites P, there are exactly l distinct real reply sites Q whose score on the n powers 2^i for 0 ≤ i < n is at least la+min(l,b).
-/

theorem voronoi_line_powers_reply (n k l a b : ℕ) (hl : l ≤ k+1)
    (hn : (k+1)*a + b + k ≤ n) (P : Finset ℝ) (hp : P.card = k) :
    ∃ Q : Finset ℝ, Q.card = l ∧ l*a + min l b ≤
      voronoi_line_reply_score ((Finset.range n).val.map (fun i => (2:ℝ)^i)) P Q := by
  let r := fun i : ℕ => (P.filter (fun p => p < (2:ℝ)^i)).card
  have hr : Monotone r := by
    intro i j hij
    apply Finset.card_le_card
    exact Finset.monotone_filter_right P (fun _ _ hu =>
      hu.trans_le (pow_le_pow_right₀ (by norm_num) hij))
  have hrk (i) : r i ≤ k := (Finset.card_filter_le _ _).trans hp.le
  let s := (Finset.range n).filter (fun i => r i = r (i+1))
  let f := fun j => (s.filter (fun i => r i = j)).card
  have hsum : (Finset.range (k+1)).card * a + b ≤ ∑ j ∈ Finset.range (k+1), f j := by
    have hc : s.card = ∑ j ∈ Finset.range (k+1), f j :=
      Finset.card_eq_sum_card_fiberwise (f := r) (fun i _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (hrk i)))
    rw [← hc, Finset.card_range]
    have hstep : n ≤ s.card + r n := voronoi_line_unchanged_ranks r hr n
    have := hrk n
    omega
  obtain ⟨t,-,ht,htot⟩ := voronoi_line_select _ f l a b
    (by rw [Finset.card_range]; exact hl) hsum
  choose q hq using voronoi_line_group_reply P r (fun _ => rfl)
  obtain ⟨Q,hQ,hcard⟩ := Infinite.exists_superset_card_eq (t.image q) l
    (Finset.card_image_le.trans ht.le)
  refine ⟨Q,hcard,htot.trans ?_⟩
  unfold f voronoi_line_reply_score
  rw [Finset.sum_card_fiberwise_eq_card_filter, Multiset.filter_map, Multiset.card_map]
  apply Finset.card_le_card (t := (Finset.range n).filter
    (fun i => ∃ z ∈ Q, ∀ p ∈ P, |(2:ℝ)^i-z| < |(2:ℝ)^i-p|))
  intro i hi
  obtain ⟨his,hit⟩ := Finset.mem_filter.mp hi
  obtain ⟨hin,he⟩ := Finset.mem_filter.mp his
  exact Finset.mem_filter.mpr ⟨hin,q (r i),hQ (Finset.mem_image_of_mem q hit),hq (r i) i rfl he⟩
