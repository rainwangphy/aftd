import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# odd_prime_moment_ceiling

Topic: graphs   Node: 6aaf7438c781

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

If Y consists of distinct odd positive integers at most R, then |Y|² + ∑Y ≤ (R+1)|Y|.
-/

theorem odd_prime_moment_ceiling (R : ℕ) (Y : Finset ℕ)
    (h : ∀ y ∈ Y, Odd y ∧ y ≤ R) :
    Y.card^2 + (∑ y ∈ Y, y) ≤ (R+1)*Y.card := by
  induction Y using Finset.induction_on_max generalizing R with
  | empty => simp
  | insert r Y hs ih =>
    have hr : r ∉ Y := fun hh => (hs _ hh).false
    obtain ⟨⟨k,hk⟩,hle⟩ := h r (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem hr,Finset.sum_insert hr]
    by_cases hn : Y.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simp only [Finset.card_empty,Finset.sum_empty,zero_add,one_pow,mul_one,add_zero]
      omega
    obtain ⟨L,hL⟩ : ∃ L : ℕ, R = L+2 := by
      obtain ⟨x,hx⟩ := hn
      obtain ⟨⟨j,hj⟩,_⟩ := h x (Finset.mem_insert_of_mem hx)
      have := hs _ hx
      exact ⟨R-2,by omega⟩
    subst R
    have prev : ∀ y ∈ Y, Odd y ∧ y ≤ L := by
      intro y hy
      obtain ⟨ho,_⟩ := h y (Finset.mem_insert_of_mem hy)
      refine ⟨ho,?_⟩
      obtain ⟨j,hj⟩ := ho
      have := hs _ hy
      omega
    nlinarith only [ih L prev,hle]
