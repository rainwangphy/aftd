import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionLabelCount
import AFTD.Kb.Tcs.MatchingRetentionSignatureSum

/-!
# matching_retention_distinct_signatures

Topic: combinatorics   Node: 83b183f97f87

Provenance: helper lemma. IN-3269. OP-4566, arXiv:1801.05471 Conjecture 3. Sufficient condition for the sharp bound, allowing a different witness in each retaining set.

The sharp maximum-matching retention bound holds in every rank if a label constant on submatchings admitting a common completion to size p distinguishes all submatchings of some p-matching inside each retaining set.
-/

open Finset Retain Retain.Cuts

theorem matching_retention_distinct_signatures {V ι : Type} [DecidableEq V] [DecidableEq ι]
    (H : Finset (Finset V)) (W : Finset V) (p : ℕ)
    (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (key : Finset (Finset V) → ι) (hk : stable H W p key)
    (rich : ∀ X ⊆ W, Pack H X p →
      ∃ M : Finset (Finset V), M.card = p ∧ fits H X M ∧ Set.InjOn key (↑M.powerset)) :
    2 ^ p * total H W p ≤ 2 ^ W.card := by
  classical
  let S := W.powerset.filter fun X => Pack H X p
  have lower (X) (x : X ∈ S) : 2 ^ p ≤ (colors H p key X).card := by
    obtain ⟨m,t⟩ := mem_filter.mp x
    obtain ⟨M,c,f,h⟩ := rich X (mem_powerset.mp m) t
    have inc : M.powerset.image key ⊆ colors H p key X := by
      intro i hi
      exact mem_biUnion.mpr ⟨M,mem_filter.mpr ⟨mem_powerset.mpr
        (fun e a => (f.1 e a).1),c,f⟩,hi⟩
    have z := card_le_card inc
    rwa [card_image_iff.mpr h,card_powerset,c] at z
  have l := sum_le_sum lower
  simp only [sum_const,smul_eq_mul,Nat.mul_comm S.card] at l
  refine l.trans ((sum_le_sum_of_subset (show S ⊆ W.powerset from filter_subset _ _)).trans ?_)
  exact matching_retention_signature_sum H W p hne hp key hk
