import AFTD.Prelude
import AFTD.Kb.Tcs.UlamOrderKernel
import AFTD.Kb.Tcs.UlamSupportProjection
import AFTD.Kb.Tcs.UlamFoldPair
import AFTD.Kb.Tcs.UlamCompleteOrderMeet
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamTwoExtraReduction
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_generator_program

Topic: combinatorics   Node: 0f6934cf1982

Provenance: original. Related work: IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276, Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/kernel-4048.md

For every natural k there exists a natural B such that for every natural t ≥ 3 the following implication holds. Assume for every m between t and t+B inclusive that any family of permutations of m symbols sharing pairwise a common subsequence of length at least t, having at least m.descFactorial (m−t) members and covered by its own full order cylinders prescribing at most t+k symbols, is a cylinder prescribing t symbols. Then for every n ≥ t any family of permutations of n symbols with that pairwise condition and covered by its own full order cylinders prescribing at most t+k symbols has size at most n.descFactorial (n−t) with equality only for a cylinder prescribing t symbols. The supports may vary within each family.
-/

set_option maxHeartbeats 1150000
open UBound Finset UFold

theorem ulam_generator_program (k : ℕ) :
    ∃ B : ℕ, ∀ t : ℕ, 3 ≤ t →
      (∀ m, t ≤ m → m ≤ t+B → ∀ G : Fam m, Anti G (m-t) →
        m.descFactorial (m-t) ≤ G.card →
        (∀ a ∈ G, ∃ S : Pool m, S.card ≤ t+k ∧ cylinder a (univ \ S) ⊆ G) →
        ∃ R : Pool m, R.card = t ∧ ∃ w : Word m, G = cylinder w (univ \ R)) →
      ∀ n, t ≤ n → ∀ F : Fam n, Anti F (n-t) →
        (∀ a ∈ F, ∃ S : Pool n, S.card ≤ t+k ∧ cylinder a (univ \ S) ⊆ F) →
        F.card ≤ n.descFactorial (n-t) ∧ (F.card = n.descFactorial (n-t) →
          ∃ T : Pool n, T.card = t ∧ ∃ p : Word n, F = cylinder p (univ \ T)) := by
  classical
  obtain ⟨B,thin⟩ := ulam_order_kernel k
  refine ⟨B,?_⟩
  intro t ht test n tn F anti gen
  rcases lt_or_ge F.card (n.descFactorial (n-t)) with low|big
  · exact ⟨low.le,fun e => (low.ne e).elim⟩
  choose! H size full using gen
  have meet (a) (af : a ∈ F) (b) (bf : b ∈ F) : ∃ U ⊆ H a ∩ H b,
      t ≤ U.card ∧ Same a b U :=
    ulam_complete_order_meet (by omega) tn F anti _ _ _ _ (full a af) (full b bf)
  obtain ⟨W,wc,allU⟩ := thin F H size meet
  let G := F.biUnion fun a => cylinder a (univ \ (H a ∩ W))
  have fg : F ⊆ G := by
    intro a af
    exact mem_biUnion.mpr ⟨a,af,mem_cylinder.mpr (Same.refl _ _)⟩
  have decomp (a) (ag : a ∈ G) : ∃ p ∈ F, Same a p (H p ∩ W) := by
    obtain ⟨p,pf,h⟩ := mem_biUnion.mp ag
    exact ⟨p,pf,by simpa using mem_cylinder.mp h⟩
  have ga : Anti G (n-t) := by
    intro a ag b bg
    obtain ⟨p,pf,ap⟩ := decomp a ag
    obtain ⟨q,qf,bq⟩ := decomp b bg
    obtain ⟨U,us,tu,pq⟩ := allU p pf q qf
    have pw : U ⊆ H p ∩ W := us.trans (inter_subset_inter inter_subset_left (Subset.refl W))
    have qw : U ⊆ H q ∩ W := us.trans (inter_subset_inter inter_subset_right (Subset.refl W))
    rw [Nat.sub_sub_self tn]
    exact tu.trans (UFold.long ((ap.mono pw).trans (pq.trans (bq.mono qw).symm)))
  have gg (a) (ag : a ∈ G) : ∃ S ⊆ W, S.card ≤ t+k ∧ cylinder a (univ \ S) ⊆ G := by
    obtain ⟨p,pf,ap⟩ := decomp a ag
    refine ⟨H p ∩ W,inter_subset_right,(card_le_card inter_subset_left).trans (size p pf),?_⟩
    intro b hb
    have ba : Same b a (H p ∩ W) := by simpa using mem_cylinder.mp hb
    exact mem_biUnion.mpr ⟨p,pf,mem_cylinder.mpr (by simpa using ba.trans ap)⟩
  have rig : ∃ T : Pool n, T.card = t ∧ ∃ p : Word n, G = cylinder p (univ \ T) := by
    by_contra bad
    obtain ⟨tw,J,ja,jb,jg,nj⟩ := ulam_support_projection (by omega) tn W G ga
      (big.trans (card_le_card fg)) gg bad
    exact nj (test _ tw wc J ja jb jg)
  obtain ⟨T,tc,p,e⟩ := rig
  have eq := UFold.inside F big T tc p (fun a af => by
    have h := fg af
    rw [e] at h
    simpa using mem_cylinder.mp h)
  refine ⟨?_,fun _ => ⟨T,tc,p,eq⟩⟩
  rw [eq,card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,tc]
