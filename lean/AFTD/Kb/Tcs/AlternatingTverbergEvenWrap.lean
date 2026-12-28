import AFTD.Prelude
import AFTD.Kb.Tcs.OrderTypeHomogeneousEvenCycle
import AFTD.Kb.Tcs.IsOrderTypeHomogeneousPullback
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_even_wrap

Topic: combinatorics   Node: 059b0cbd1dc4

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

In even dimension and for r ≥ 2, if length n guarantees tolerance t and r divides n+1, then length n+1 guarantees tolerance t+1.
-/

set_option maxHeartbeats 1600000

/-- In even dimension and for r ≥ 2, if length n guarantees tolerance t and r divides n+1, then length n+1 guarantees tolerance t+1. -/
theorem alternating_tverberg_even_wrap {d n r t : ℕ} (hd : Even d) (hr : 2 ≤ r)
    (hdiv : r ∣ n+1) (h : alternating_tverberg_tolerant d r t n) :
    alternating_tverberg_tolerant d r (t+1) (n+1) := by
  intro p hp Y hY
  haveI : NeZero r := ⟨by omega⟩
  obtain ⟨k,hk⟩ : ∃ k : Fin (n+1), (Y.erase k).card ≤ t := by
    by_cases hne : Y.Nonempty
    · obtain ⟨j,hj⟩ := hne
      exact ⟨j, by rw [Finset.card_erase_of_mem hj]; omega⟩
    · exact ⟨0, by simp [Finset.not_nonempty_iff_eq_empty.mp hne]⟩
  let e : Fin n ↪o Fin (n+1) := OrderEmbedding.ofStrictMono Fin.succ (by
    intro a b hab
    simpa using hab)
  let s : Fin n → Fin (n+1) := finCycle k ∘ e
  have hq : is_order_type_homogeneous d n (p ∘ s) :=
    is_order_type_homogeneous_pullback _ _ _ _ (order_type_homogeneous_even_cycle hd p hp k) e
  have hv (a : Fin n) : s a ≠ k := by
    intro ha
    have h0 : finCycle k 0 = k := by simp
    exact Fin.succ_ne_zero a ((finCycle k).injective (ha.trans h0.symm))
  let Z := Finset.univ.filter fun a => s a ∈ Y
  have hZ : Z.card ≤ t := by
    refine le_trans (Finset.card_le_card_of_injOn s ?_
      (((finCycle k).injective.comp e.injective).injOn)) hk
    intro a ha
    exact Finset.mem_erase.mpr ⟨hv a, (Finset.mem_filter.mp ha).2⟩
  obtain ⟨x,hx⟩ := h _ hq Z hZ
  refine ⟨x, Set.mem_iInter.mpr fun i => ?_⟩
  let c : Fin r := ⟨(1+k.val)%r, Nat.mod_lt _ (by omega)⟩
  refine convexHull_mono ?_ (Set.mem_iInter.mp hx (i-c))
  rintro _ ⟨a,⟨ha,ha'⟩,rfl⟩
  refine ⟨s a, ⟨?_,fun hbad => ha' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbad⟩)⟩,rfl⟩
  change ((a.val + 1 + k.val) % (n+1)) % r = i.val
  rw [Nat.mod_mod_of_dvd _ hdiv, Nat.add_assoc, Nat.add_mod, ha]
  change ((i-c)+c).val = i.val
  rw [sub_add_cancel]
