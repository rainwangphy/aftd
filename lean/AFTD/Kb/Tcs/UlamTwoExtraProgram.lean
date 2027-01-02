import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTwoExtraReduction
import AFTD.Kb.Tcs.UlamSupportProjection
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamFoldPair

/-!
# ulam_two_extra_program

Topic: combinatorics   Node: 168bc58ccec9

Provenance: original. Related work: IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276, Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/folding-4048.md

Let t be a natural number at least 3. Assume for each m from t to t+6 inclusive that every family G of permutations of m labels with pairwise longest common subsequence at least t, at least m.descFactorial (m−t) members, and covered by its own full order cylinders on at most t+2 labels, equals a cylinder prescribing t labels. Then for every n ≥ t every family F of permutations of n labels with that pairwise requirement and covered by its own full order cylinders on at most t+2 labels has size at most n.descFactorial (n−t), with equality only for a cylinder prescribing t labels. The supports in a cover may vary with the member.
-/

set_option maxHeartbeats 1150000
open UBound Finset UFold

theorem ulam_two_extra_program {t : ℕ} (ht : 3 ≤ t)
    (test : ∀ m, t ≤ m → m ≤ t+6 → ∀ G : Fam m, Anti G (m-t) →
      m.descFactorial (m-t) ≤ G.card →
      (∀ a ∈ G, ∃ S : Pool m, S.card ≤ t+2 ∧ cylinder a (univ \ S) ⊆ G) →
      ∃ R : Pool m, R.card = t ∧ ∃ w : Word m, G = cylinder w (univ \ R))
    {n : ℕ} (tn : t ≤ n) (F : Fam n) (ha : Anti F (n-t))
    (gen : ∀ a ∈ F, ∃ S : Pool n, S.card ≤ t+2 ∧ cylinder a (univ \ S) ⊆ F) :
    F.card ≤ n.descFactorial (n-t) ∧ (F.card = n.descFactorial (n-t) →
      ∃ T : Pool n, T.card = t ∧ ∃ p : Word n, F = cylinder p (univ \ T)) := by
  classical
  rcases lt_or_ge F.card (n.descFactorial (n-t)) with h|big
  · exact ⟨h.le,fun e => (h.ne e).elim⟩
  have rig : ∃ T : Pool n, T.card = t ∧ ∃ p : Word n, F = cylinder p (univ \ T) := by
    by_contra bad
    obtain ⟨Q,G,_,tq,qc,ga,gain,gg,ng⟩ := ulam_two_extra_reduction ht tn univ F ha big
      (fun a af => by
        obtain ⟨S,sc,sf⟩ := gen a af
        exact ⟨S,subset_univ _,sc,sf⟩) bad
    obtain ⟨_,J,ja,jb,jg,nj⟩ := ulam_support_projection (by omega) tn Q G ga (big.trans gain) gg ng
    exact nj (test Q.card tq qc J ja jb jg)
  obtain ⟨T,tc,w,eq⟩ := rig
  refine ⟨?_,fun _ => ⟨T,tc,w,eq⟩⟩
  rw [eq,card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,tc]
