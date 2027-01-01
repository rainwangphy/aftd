import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamThreePivots
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_three_projection_cap

Topic: combinatorics   Node: 476b9cfec7dd

Provenance: helper lemma. IN-3823, OP-4544, arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6 Problem 2. See state/campaigns/ulam_anticode_conjecture/triples.md. Necessary condition for the fixed-length approach.

Suppose n≥3 and every two members of F agree in relative order on at least three labels. Split the labels into S and its complement. If every permutation in P is obtained from some member of F by interleaving its two subwords on those parts then twice the size of P is at most n!.
-/

open UBound Finset

theorem ulam_three_projection_cap {n : ℕ} (hn : 3 ≤ n) (F : UBound.Fam n)
    (ha : UBound.Anti F (n-3)) (S : UBound.Pool n) (P : UBound.Fam n)
    (hp : ∀ w ∈ P, ∃ a ∈ F, UBound.Same w a S ∧ UBound.Same w a (Finset.univ \ S)) :
    2*P.card ≤ n.factorial := by
  classical
  have dis : Disjoint P (P.image (@UWinding.reverse n)) := by
    refine disjoint_left.mpr ?_
    intro z hz him
    obtain ⟨w, hw, rfl⟩ := mem_image.mp him
    obtain ⟨a, hfa, aS, aT⟩ := hp w hw
    obtain ⟨b, hfb, bS, bT⟩ := hp _ hz
    have bd := UBound.dist_of_lcs (ha a hfa b hfb)
    obtain ⟨U, sub, cardU, agree⟩ := UBound.deletion a b univ
    let V := univ \ U
    have three : 3 ≤ V.card := by
      dsimp only [V]
      rw [card_sdiff_of_subset sub, card_univ, Fintype.card_fin]
      omega
    -- Each part contributes at most one letter to the common subsequence.
    have one {T : Pool n} (aw : Same w a T) (bw : Same (UWinding.reverse w) b T) :
        (V ∩ T).card ≤ 1 := by
      have opp : Same w (UWinding.reverse w) (V ∩ T) :=
        ((aw.mono inter_subset_right).trans (agree.mono inter_subset_left)).trans
          (bw.symm.mono inter_subset_right)
      refine card_le_one.mpr ?_
      intro x hx y hy
      by_contra hxy
      have e := opp x hx y hy
      change w.symm x < w.symm y ↔ (w.symm x).rev < (w.symm y).rev at e
      rw [Fin.rev_lt_rev] at e
      rcases lt_or_gt_of_ne (w.symm.injective.ne hxy) with h | h
      · exact (not_lt_of_ge h.le) (e.mp h)
      · exact (not_lt_of_ge h.le) (e.mpr h)
    have cover : V ⊆ (V ∩ S) ∪ (V ∩ (univ \ S)) := by
      intro x hx
      by_cases h : x ∈ S
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, h⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩)
    have bound := (card_le_card cover).trans (card_union_le _ _)
    have left := one aS bS
    have right := one aT bT
    omega
  have inv : Function.Involutive (@UWinding.reverse n) := UWinding.rev_rev
  have bound := card_le_univ (P ∪ P.image (@UWinding.reverse n))
  rw [card_union_of_disjoint dis, card_image_of_injective _ inv.injective] at bound
  simpa only [two_mul, Word, Fintype.card_perm, Fintype.card_fin] using bound
