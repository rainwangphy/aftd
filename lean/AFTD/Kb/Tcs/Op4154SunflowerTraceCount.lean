import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileTraceCount
import AFTD.Kb.Tcs.IsSunflower
import AFTD.Kb.Tcs.ColoringProfilePrivateWordCount
import AFTD.Kb.Tcs.ColoringProfileSunflowerTraceEncoding

/-!
# op_4154_sunflower_trace_count

Topic: information   Node: d00226553a4c

Provenance: original. Related work: arXiv:2612.27023

For integers t, c, n and any sunflower F of t c-element subsets covering Fin q with kernel C, the number of distinct length-n output trace tuples coloring_profile_trace_count F n equals the sum over j from 0 to n of C.card^j * (c - C.card)^(n - j) * Nat.choose (t * (j + 1) + n - j - 1) (n - j).
-/

set_option maxHeartbeats 1800000

/-- The trace count of any sunflower profile equals the closed-form sunflower sum. -/
theorem op_4154_sunflower_trace_count
    (t c n : ℕ) (q : ℕ) (F : Finset (Finset (Fin q))) (C : Finset (Fin q))
    (hcard : F.card = t) (hunif : ∀ I ∈ F, I.card = c) (hcov : F.biUnion id = Finset.univ)
    (hsun : IsSunflower F C) :
    coloring_profile_trace_count F n =
      ∑ j ∈ Finset.range (n + 1), C.card ^ j * (c - C.card) ^ (n - j) * Nat.choose (t * (j + 1) + n - j - 1) (n - j) := by
  classical
  rcases F.eq_empty_or_nonempty with h|h
  · subst F
    have hq : q = 0 := by
      simpa using (congrArg Finset.card hcov).symm
    subst q
    have cz : C = ∅ := by ext i; exact i.elim0
    subst C
    rw [←hcard,Finset.card_empty]
    cases n with
    | zero =>
      simp [coloring_profile_trace_count]
    | succ n =>
      have e : (Finset.univ : Finset (Fin (n+1) → Fin 0)) = ∅ := by
        ext w
        exact (w 0).elim0
      rw [coloring_profile_trace_count,e,Finset.image_empty,Finset.card_empty]
      symm
      apply Finset.sum_eq_zero
      intro j _
      cases j with
      | zero =>
        simp
      | succ j => simp
  rw [coloring_profile_sunflower_trace_encoding F C n h hcov hsun]
  unfold TraceSlots.Record
  rw [Fintype.card_sigma,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have sz (i : TraceSlots.Pos F j.val) :
      Fintype.card (TraceSlots.Letter F C j.val i) = c - C.card := by
    unfold TraceSlots.Letter
    rw [Fintype.card_coe,Finset.card_sdiff_of_subset (hsun.1 _ i.2.property),hunif _ i.2.property]
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
      coloring_profile_private_word_count _ _ (c-C.card) sz]
  have z : Fintype.card (TraceSlots.Pos F j.val) = t*(j.val+1) := by
    unfold TraceSlots.Pos
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,hcard,Nat.mul_comm]
  rw [z, Nat.mul_assoc, Nat.add_sub_assoc (Nat.le_of_lt_succ j.isLt)]
