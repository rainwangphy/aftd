import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLayoutDoubleSlack
import AFTD.Kb.Tcs.UlamLayoutLocalRate
import AFTD.Kb.Tcs.UlamFiveReverseTests
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamFewHolesLayoutRate
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_reverse_test_rigidity

Topic: combinatorics   Node: b3ffd40df190

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/reverse-3959.md

For each natural t≥39 there is a positive natural K uniform in n. Let S be t marks and I a subset of at least five of them. Let F satisfy Anti F (n−t), and let G be a subfamily with UReverseMark.Tests I S F G. Suppose n.descFactorial (n−t) ≤ F.card and K times (F.card−G.card) is strictly less than n.descFactorial (n−t). Then F equals cylinder w (univ ∖ S) for some word w.
-/

set_option maxHeartbeats 800000
open UBound UGapNeighbors UGapSpin UGapSlack Finset

theorem ulam_reverse_test_rigidity (t : ℕ) (ht : 39 ≤ t) :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, ∀ S I : Pool n, S.card = t → I ⊆ S → 5 ≤ I.card →
      ∀ F G : Fam n, Anti F (n-t) → G ⊆ F → UReverseMark.Tests I S F G →
      n.descFactorial (n-t) ≤ F.card →
      K * (F.card-G.card) < n.descFactorial (n-t) →
      ∃ w : Word n, F = cylinder w (univ \ S) := by
  obtain ⟨M,mp,rig⟩ := ulam_layout_local_rate t ht
  obtain ⟨L,lp,slack⟩ := ulam_layout_double_slack t ht
  refine ⟨M*L,by positivity,?_⟩
  intro n S I st sub large F G ha gf test big few
  have cap := ulam_five_reverse_tests S I sub large F G (by rwa [st]) gf test
  have high : G.card ≤ UGapSlack.mass S F := by
    rw [← UGapSpin.total S G]
    refine sum_le_sum fun p _ => le_min (cap.1 p) (card_le_card ?_)
    intro a h
    obtain ⟨ag,ap⟩ := mem_line.mp h
    exact mem_line.mpr ⟨gf ag,ap⟩
  have count := slack n S st F ha
  change L * UGapSlack.mass S F + _ ≤ _ at count
  have bound : (UGapNeighbors.holes S F).card ≤ L * (F.card-G.card) := by
    have a := Nat.mul_le_mul_left L high
    have b := Nat.mul_le_mul_left L big
    rw [Nat.mul_sub]
    omega
  rw [mul_assoc] at few
  exact (rig _ _ st _ ha ((Nat.mul_le_mul_left _ bound).trans_lt few)).2 big
