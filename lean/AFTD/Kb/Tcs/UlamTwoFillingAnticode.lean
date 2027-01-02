import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamDoubleLayoutRigidity
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict

/-!
# ulam_two_filling_anticode

Topic: combinatorics   Node: 3f2ede1c5063

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/rotation-3959.md

At common length t≥5, if for one fixed set S of t labels every placement of the other labels occurs in at most two members of the anticode, its size is at most n!/t! and equality requires the cylinder on S.
-/

open UBound Finset UGapSpin

theorem ulam_two_filling_anticode {n : ℕ} (S : Pool n) (sc : 5 ≤ S.card)
    (F : Fam n) (ha : Anti F (n-S.card))
    (cap : ∀ p : Word n, (line S F p).card ≤ 2) :
    F.card ≤ n.descFactorial (n-S.card) ∧
    (F.card = n.descFactorial (n-S.card) → ∃ w : Word n, F = cylinder w (univ \ S)) := by
  have h := ulam_double_layout_rigidity S sc F ha
  simp only [fun p => min_eq_right (cap p),UGapSpin.total] at h
  exact ⟨h.1,fun e => h.2 e.ge⟩
