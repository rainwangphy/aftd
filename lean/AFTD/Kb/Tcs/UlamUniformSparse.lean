import AFTD.Prelude
import AFTD.Kb.Tcs.UlamUniformOutsiderLoss
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_uniform_sparse

Topic: combinatorics   Node: b2feb8bdac48

Provenance: helper lemma. IN-3890, OP-4544. Uniform sparse implication for ulam_growing_anticode. See state/campaigns/ulam_anticode_conjecture/redistribution.md and arXiv:2403.02276 Conjecture 1.

For some absolute T and every n=d+t with t≥T, an anticode of size at least the falling factorial n descending d is an entire cylinder if one prescribed order on t labels contains a subfamily missing at most the fraction 2^(−ceil(log₂(t+2))^12) of that falling factorial.
-/

set_option maxHeartbeats 1200000
open Finset UBound

theorem ulam_uniform_sparse :
    ∃ T : ℕ, ∀ n t d : ℕ, n = d+t → T ≤ t →
      ∀ F : UBound.Fam n, UBound.Anti F d → n.descFactorial d ≤ F.card →
        ∀ (V : UBound.Pool n) (v : UBound.Word n), V.card = t →
          ∀ G ⊆ F, (∀ a ∈ G, UBound.Same a v V) →
          2^((Nat.clog 2 (t+2))^12) * (n.descFactorial d - G.card) ≤ n.descFactorial d →
          ∃ (Q : UBound.Pool n) (z : UBound.Word n), Q.card=d ∧ F=UBound.cylinder z Q := by
  classical
  obtain ⟨T,losses⟩ := ulam_uniform_outsider_loss
  obtain ⟨S,high⟩ := USolid.threshold T (2^48)
  refine ⟨S,?_⟩
  intro n t d dn st F anti big V v vt G gf pure tiny
  let r := Nat.clog 2 (t+2)
  obtain ⟨tt,ht,rp⟩ := high t st
  change 2^48 ≤ r at rp
  let Q : Pool n := univ \ V
  have undo : univ \ Q = V := by ext; simp [Q]
  have size : Q.card = d := by
    unfold Q
    rw [card_sdiff_of_subset (subset_univ V),card_univ,Fintype.card_fin,vt]
    omega
  refine ⟨Q,v,size,eq_of_subset_of_card_le ?_ ?_⟩
  · let P := F ∩ cylinder v Q
    have pureP (x) (hx : x ∈ P) : Same x v V := by
      have h := mem_cylinder.mp (mem_inter.mp hx).2
      rwa [undo] at h
    have gp : G ⊆ P := fun x hx => mem_inter.mpr
      ⟨gf hx,mem_cylinder.mpr (by rw [undo]; exact pure x hx)⟩
    have mp : 0 < n.descFactorial d := Nat.descFactorial_pos.mpr (by omega)
    have cap : 64*(n.descFactorial d - P.card) ≤ n.descFactorial d := by
      have pay : 64 ≤ 2^(r^12) := by
        have := Nat.le_self_pow (by decide : 12 ≠ 0) r
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ r^12 by omega)
      exact (Nat.mul_le_mul pay (Nat.sub_le_sub_left (card_le_card gp) _)).trans tiny
    intro b bf
    by_contra outside
    let O := F \ P
    have one : O.Nonempty := ⟨b,mem_sdiff.mpr ⟨bf,fun h => outside (mem_inter.mp h).2⟩⟩
    have loss : n.descFactorial d - P.card ≤ O.card := by
      unfold O
      rw [card_sdiff_of_subset (show P ⊆ F from inter_subset_left)]
      exact Nat.sub_le_sub_right big _
    have out (a) (ha : a ∈ O) : ¬ Same a v V := by
      intro agree
      obtain ⟨af,ap⟩ := mem_sdiff.mp ha
      exact ap (mem_inter.mpr ⟨af,mem_cylinder.mpr (by rw [undo]; exact agree)⟩)
    have cross (x) (hx : x ∈ O) (y) (hy : y ∈ P) : t ≤ ulam_lcs n x y := by
      have h := anti x (mem_sdiff.mp hx).1 y (mem_inter.mp hy).1
      rwa [show n-d = t by omega] at h
    have bound := losses n t d dn tt V vt v O P out pureP cross
    have gain : 64*O.card ≤ 2^(r^2)*O.card := by
      have := Nat.le_self_pow (by decide : 2 ≠ 0) r
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 6 ≤ r^2 by omega))
    have pos := card_pos.mpr one
    exact (lt_min (by omega : 32*(n.descFactorial d - P.card) < n.descFactorial d)
      (by omega : 32*(n.descFactorial d - P.card) < 2^(r^2)*O.card)).not_ge bound
  · rw [card_cylinder,size]
    exact big
