import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxRainbowForcedOrder
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_priority_mixed_offer

Topic: fair_division   Node: 01dcf46d896a

Provenance: helper lemma. OP-7, IN-3640. Partial EFX via a fixed priority bundle. Compare arXiv:2102.10654, Sections 4 and 5.

In a cyclic list with direct safe strict offers of each retained part plus one common spare, suppose each such offer has its successor as sole winner on the list. Assume the second row covers the first seat and outside rows cover all retained parts mixed with the discarded first part. Then some noninitial retained part mixed with that discarded part contains a safe offer won by the initial row or by a row later than its donor.
-/

-- Scan from a fixed discarded part until some mixed bundle is strictly wanted.
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m)
end EfxPriorityPool
open Finset EfxReach EfxRainbow EfxPriorityPool
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem efx_priority_mixed_offer {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m)
    {V : Finset (Fin n)} {p : ℕ → Fin n} (hu : ∀ i g, 0 < u i g) (hx : is_partial_allocation X)
    (cy : tour V p) (sz : 2 ≤ V.card)
    (h : Fin m) (hg : h ∈ spare X) (F : Table n m)
    (sub : ∀ i ∈ V, F i ⊆ X i)
    (direct : ∀ i, i < V.card → gets u X (p (i+1)) (insert h (F (p i))))
    (only : ∀ i, i < V.card → ∀ b ∈ V, win u X b (insert h (F (p i))) → b = p (i+1))
    (low : ¬win u X (p 1) (X (p 0)))
    (outside : ∀ i, i < V.card → ∀ b, b ∉ V → ¬win u X b (F (p i) ∪ (X (p 0) \ F (p 0)))) :
    ∃ i, 0 < i ∧ i < V.card ∧ ∃ b, b < V.card ∧ (b = 0 ∨ i < b) ∧
      ∃ T ⊆ F (p i) ∪ (X (p 0) \ F (p 0)), gets u X (p b) T := by
  classical
  let L := X (p 0) \ F (p 0)
  let M := fun i => F (p i) ∪ L
  have h0 : 0 < V.card := by omega
  have h1 : 1 < V.card := by omega
  have inV := cy.1.1
  have inj := cy.1.2
  have wrap : p V.card = p 0 := by simpa using cy.2.1 0
  have proper (i : ℕ) (hi : i < V.card) : h ∉ F (p i) :=
    fun hh => (mem_filter.mp hg).2 (p i) (sub _ (inV i hi) hh)
  have addh (b : Fin n) (i : ℕ) (hi : i < V.card) :
      val u b (insert h (F (p i))) = u b h + val u b (F (p i)) :=
    sum_insert (proper i hi)
  have decomp (b : Fin n) :
      val u b L + val u b (F (p 0)) = val u b (X (p 0)) :=
    sum_sdiff (sub _ (inV 0 h0))
  have mixval (b : Fin n) (i : ℕ) (lo : 0 < i) (hi : i < V.card) :
      val u b (M i) = val u b (F (p i)) + val u b L := by
    have ne : p i ≠ p 0 := fun bad => (Nat.ne_of_gt lo) (inj i hi 0 h0 bad)
    have dis : Disjoint (F (p i)) L :=
      (hx _ _ ne).mono (sub _ (inV i hi)) sdiff_subset
    exact sum_union dis
  have pos (b : Fin n) (i : ℕ) (hi : i < V.card) (eq : p (i+1) = b) :
      own u X b < u b h + val u b (F (p i)) := by
    rw [← addh _ _ hi, ← eq]
    exact (direct i hi).2
  have neg (b : Fin n) (hb : b ∈ V) (i : ℕ) (hi : i < V.card) (ne : b ≠ p (i+1)) :
      u b h + val u b (F (p i)) ≤ own u X b := by
    rw [← addh _ _ hi]
    exact le_of_not_gt (fun w => ne (only i hi b hb w))
  have first : win u X (p 0) (M (V.card - 1)) := by
    have last : V.card - 1 < V.card := by omega
    have yes := pos (p 0) _ last (by rw [Nat.sub_add_cancel (by omega : 1 ≤ V.card), wrap])
    have no := neg (p 0) (inV 0 h0) 0 h0
      (fun bad => Nat.zero_ne_one (inj 0 h0 1 h1 bad))
    have dec : val u (p 0) L + val u (p 0) (F (p 0)) = own u X (p 0) := decomp _
    unfold win
    rw [mixval (p 0) (V.card - 1) (by omega) last]
    linarith only [yes,no,dec]
  let P := fun i => 0 < i ∧ ∃ b, win u X b (M i)
  let D := (range V.card).filter P
  have dn : D.Nonempty :=
    ⟨V.card - 1,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,p 0,first⟩⟩
  obtain ⟨i,di,least⟩ := D.exists_min_image id dn
  obtain ⟨ri,lo,a,wa⟩ := mem_filter.mp di
  have hi := mem_range.mp ri
  obtain ⟨T,ts,c,wc⟩ := shrink u X wa
  have cm : win u X c (M i) := by
    have le : val u c T ≤ val u c (M i) :=
      sum_le_sum_of_subset_of_nonneg ts (fun x _ _ => (hu c x).le)
    exact lt_of_lt_of_le wc.2 le
  have cv : c ∈ V := by
    by_contra out
    exact outside i hi c out cm
  obtain ⟨b,hb,rfl⟩ := cy.2.2 c cv
  refine ⟨i,lo,hi,b,hb,?_,T,ts,wc⟩
  by_contra! wrong
  obtain ⟨nz,bi⟩ := wrong
  have ne : p b ≠ p (i+1) := by
    intro bad
    by_cases hn : i+1 < V.card
    · have := inj b hb (i+1) hn bad
      omega
    rw [show i+1 = V.card by omega,wrap] at bad
    exact nz (inj b hb 0 h0 bad)
  have no := neg (p b) (inV b hb) i hi ne
  have yes := pos (p b) (b - 1) (by omega) (by rw [Nat.sub_add_cancel (by omega : 1 ≤ b)])
  unfold win at cm
  rw [mixval _ _ lo hi] at cm
  by_cases b1 : b = 1
  · subst b
    apply low
    unfold win
    rw [show 1 - 1 = (0 : ℕ) by decide] at yes
    linarith only [no,yes,cm,decomp (p 1)]
  have prev : win u X (p b) (M (b - 1)) := by
    unfold win
    rw [mixval (p b) (b-1) (by omega) (by omega)]
    linarith only [no,yes,cm]
  have small := least (b - 1)
    (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,p b,prev⟩)
  change i ≤ b - 1 at small
  omega
