import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSparseOrdersStability
import AFTD.Kb.Tcs.UlamReverseTestRigidity
import AFTD.Kb.Tcs.UlamLayoutDoubleSlack
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamLayoutLocalRate
import AFTD.Kb.Tcs.UlamFewHolesLayoutRate
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_approximate_sparse_orders

Topic: combinatorics   Node: 735e9ad25fe6

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

For each natural t at least 39 there exists a positive natural K uniform in n. Let Q be a pool of t+1 labels in Fin n and let G be a subfamily of F with F satisfying UBound.Anti F (n−t). Suppose (G.image (fun a => UPoint.read a Q)).card < 2*t. If n.descFactorial (n−t) ≤ F.card and K * (F.card−G.card) < n.descFactorial (n−t), then there are x in Q and a word p with F = UBound.cylinder p (Finset.univ ∖ Q.erase x).
-/

theorem ulam_approximate_sparse_orders :
    ∀ t : ℕ, 39 ≤ t → ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, ∀ Q : UBound.Pool n, Q.card = t+1 → ∀ F G : UBound.Fam n, UBound.Anti F (n-t) → G ⊆ F → (G.image (fun a => UPoint.read a Q)).card < 2*t → n.descFactorial (n-t) ≤ F.card → K * (F.card-G.card) < n.descFactorial (n-t) → ∃ x ∈ Q, ∃ p : UBound.Word n, F = UBound.cylinder p (Finset.univ \ Q.erase x) := by
  intro t ht
  obtain ⟨M, mp, rig⟩ := ulam_layout_local_rate t ht
  obtain ⟨L, lp, slack⟩ := ulam_layout_double_slack t ht
  refine ⟨M * L * (1 + 2 * t * (4 * t + 1)), by positivity, ?_⟩
  intro n Q size F G ha gf few big lt_few
  have ht3 : 3 ≤ t := by omega
  have haG : UBound.Anti G (n - t) := fun a ha1 b hb1 => ha a (gf ha1) b (gf hb1)
  obtain ⟨x, xq, p, h_stab⟩ := ulam_sparse_orders_stability ht3 Q size G haG few
  let S := Q.erase x
  have st : S.card = t := by
    rw [Finset.card_erase_of_mem xq, size]
    rfl
  let cyl := UBound.cylinder p (Finset.univ \ S)
  let B := G ∩ cyl
  have hBG : B ⊆ G := Finset.inter_subset_left
  have hBF : B ⊆ F := hBG.trans gf
  have hBS : ∀ a ∈ B, UBound.Same a p S := by
    intro a haB
    have ha_cyl : a ∈ cyl := Finset.inter_subset_right haB
    have hS : Finset.univ \ (Finset.univ \ S) = S := Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
    rw [UBound.mem_cylinder, hS] at ha_cyl
    exact ha_cyl
  have high : B.card ≤ UGapSlack.mass S F := by
    rw [← UGapSpin.total S B]
    refine Finset.sum_le_sum fun q _ => le_min ?_ (Finset.card_le_card ?_)
    · have h1 : (UGapSpin.line S B q).card ≤ 1 := by
        rw [Finset.card_le_one_iff]
        intro a b ha1 hb1
        rw [UGapSpin.mem_line] at ha1 hb1
        have agr : UGapSpin.Agree S a b := fun y hy => (ha1.2 y hy).symm.trans (hb1.2 y hy)
        have sam : UBound.Same a b S := fun y hy z hz => (hBS a ha1.1 y hy z hz).trans (hBS b hb1.1 y hy z hz).symm
        exact UGapSpin.Agree.fill agr sam
      omega
    · intro a ha1
      rw [UGapSpin.mem_line] at ha1 ⊢
      exact ⟨hBF ha1.1, ha1.2⟩
  have count := slack n S st F ha
  change L * UGapSlack.mass S F + _ ≤ _ at count
  have bound : (UGapNeighbors.holes S F).card ≤ L * (F.card - B.card) := by
    have a := Nat.mul_le_mul_left L high
    have b := Nat.mul_le_mul_left L big
    rw [Nat.mul_sub]
    omega
  have hB_diff : F.card - B.card ≤ (1 + 2 * t * (4 * t + 1)) * (F.card - G.card) := by
    have hBG_diff : G \ B = G \ cyl := Finset.sdiff_inter_self_left G cyl
    have hG_card : G.card - B.card = (G \ B).card := (Finset.card_sdiff_of_subset hBG).symm
    rw [hBG_diff] at hG_card
    have hFB : F.card - B.card = (F.card - G.card) + (G.card - B.card) := by
      have h1 := Finset.card_le_card hBG
      have h2 := Finset.card_le_card gf
      omega
    rw [hFB, hG_card]
    have h_diff_le : n.descFactorial (n - t) - G.card ≤ F.card - G.card := by omega
    have h_stab' : (G \ cyl).card ≤ 2 * t * (4 * t + 1) * (F.card - G.card) :=
      h_stab.trans (Nat.mul_le_mul_left _ h_diff_le)
    have : (1 + 2 * t * (4 * t + 1)) * (F.card - G.card) =
        (F.card - G.card) + 2 * t * (4 * t + 1) * (F.card - G.card) := by
      ring
    omega
  have holes_bound : M * (UGapNeighbors.holes S F).card < n.descFactorial (n - t) := by
    calc M * (UGapNeighbors.holes S F).card
      _ ≤ M * (L * (F.card - B.card)) := Nat.mul_le_mul_left M bound
      _ ≤ M * (L * ((1 + 2 * t * (4 * t + 1)) * (F.card - G.card))) :=
        Nat.mul_le_mul_left M (Nat.mul_le_mul_left L hB_diff)
      _ = M * L * (1 + 2 * t * (4 * t + 1)) * (F.card - G.card) := by ring
      _ < n.descFactorial (n - t) := lt_few
  obtain ⟨w, hw⟩ := (rig n S st F ha holes_bound).2 big
  exact ⟨x, xq, w, hw⟩
