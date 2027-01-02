import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFixedCylinderStability
import AFTD.Kb.Tcs.UlamTwiceOrderStability
import AFTD.Kb.Tcs.UlamTwiceOrderAnticode
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_approximate_twice_orders

Topic: combinatorics   Node: 97d223cc7322

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/swap-4048.md.

For each t≥3 there is K>0 independent of n. Suppose F is a family of permutations sharing t letters in order pairwise and |F|≥n!/t!. If removing fewer than n!/(K t!) rows leaves at most 2t orders on some t+1 letters Q, the whole family prescribes the order of Q minus one label.
-/

open Finset UBound UPoint

theorem ulam_approximate_twice_orders :
    ∀ t : ℕ, 3 ≤ t → ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, ∀ Q : Pool n, Q.card = t+1 →
      ∀ F G : Fam n, Anti F (n-t) → G ⊆ F →
      (G.image (fun a => UPoint.read a Q)).card ≤ 2*t →
      n.descFactorial (n-t) ≤ F.card → K * (F.card-G.card) < n.descFactorial (n-t) →
      ∃ x ∈ Q, ∃ p : Word n, F = cylinder p (univ \ Q.erase x) := by
  intro t ht
  obtain ⟨R, hR⟩ := ulam_twice_order_stability t ht
  obtain ⟨M, hM_pos, hM⟩ := ulam_fixed_cylinder_stability t 2 ht (by decide)
  refine ⟨M * (R + 1), mul_pos hM_pos (Nat.succ_pos R), ?_⟩
  intro n Q hQ F G hAnti hGF hfewG hF hK
  have hAntiG : Anti G (n - t) := fun a ha b hb => hAnti a (hGF ha) b (hGF hb)
  obtain ⟨x, hx, p, hGp⟩ := hR Q hQ G hAntiG hfewG
  refine ⟨x, hx, p, ?_⟩
  classical
  let C := Q.erase x
  have hC : C.card = t := by
    rw [card_erase_of_mem hx, hQ]
    rfl
  let P := cylinder p (univ \ C)
  change (G \ P).card ≤ R * (n.descFactorial (n - t) - G.card) at hGp
  have hP_eq : P = (univ : Fam n).filter (fun b => Same b p C) := by
    ext a
    rw [mem_cylinder, mem_filter, and_iff_right (mem_univ a)]
    rw [Finset.sdiff_sdiff_eq_self (subset_univ C)]
  have hP_card : P.card = n.descFactorial (n - t) := by
    have h1 : (univ \ C).card = n - t := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hC]
    rw [card_cylinder, h1]
  have hQ_le_n : Q.card ≤ (univ : Pool n).card := card_le_univ Q
  rw [card_univ, Fintype.card_fin, hQ] at hQ_le_n
  have hnt_le_n : n - t ≤ n := by omega
  have hdesc_le_fact : n.descFactorial (n - t) ≤ n.factorial := by
    have h1 : 1 ≤ (n - (n - t)).factorial := Nat.factorial_pos _
    have h2 := Nat.factorial_mul_descFactorial hnt_le_n
    nlinarith
  have hPF_le_PG : (P \ F).card ≤ (P \ G).card :=
    card_le_card (sdiff_subset_sdiff subset_rfl hGF)
  have h_sum : (P \ G).card + G.card = P.card + (G \ P).card := by
    have h1 := card_sdiff_add_card_inter P G
    have h2 := card_sdiff_add_card_inter G P
    rw [inter_comm] at h2
    omega
  have hG_le_P : G.card ≤ P.card := by
    by_contra! h
    have hz : n.descFactorial (n - t) - G.card = 0 := by
      rw [← hP_card]
      exact Nat.sub_eq_zero_of_le (le_of_lt h)
    rw [hz, mul_zero] at hGp
    omega
  have hPG : (P \ G).card ≤ (R + 1) * (F.card - G.card) := by
    have h4 : (P \ G).card = (P.card - G.card) + (G \ P).card := by omega
    have h5 : P.card - G.card ≤ F.card - G.card := by
      rw [hP_card]
      omega
    have h6 : (G \ P).card ≤ R * (F.card - G.card) := by
      rw [← hP_card] at hGp
      exact le_trans hGp (Nat.mul_le_mul_left R h5)
    calc
      (P \ G).card = (P.card - G.card) + (G \ P).card := h4
      _ ≤ (F.card - G.card) + R * (F.card - G.card) := by omega
      _ = (R + 1) * (F.card - G.card) := by ring
  have hPF : (P \ F).card ≤ (R + 1) * (F.card - G.card) := le_trans hPF_le_PG hPG
  have hM_PF : M * (P \ F).card ≤ (M * (R + 1)) * (F.card - G.card) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left M hPF
  have hM_lt : M * (P \ F).card < n.factorial :=
    lt_of_lt_of_le (lt_of_le_of_lt hM_PF hK) hdesc_le_fact
  have hM_spec := hM C hC F p hAnti
  rw [← hP_eq] at hM_spec
  have h_two := hM_spec hM_lt
  have hFP : (F \ P).card + (F ∩ P).card = F.card := card_sdiff_add_card_inter F P
  have hPF_inter : (P \ F).card + (F ∩ P).card = P.card := by
    rw [inter_comm]
    exact card_sdiff_add_card_inter P F
  have h_P_le_F : P.card ≤ F.card := by
    rw [hP_card]
    exact hF
  have h3 : (P \ F).card ≤ (F \ P).card := by omega
  have h4 : (F \ P).card = 0 := by omega
  have h5 : (P \ F).card = 0 := by omega
  rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h4 h5
  exact Subset.antisymm h4 h5
