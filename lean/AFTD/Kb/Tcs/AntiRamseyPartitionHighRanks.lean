import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PersuasionLymSumLe

/-!
# anti_ramsey_partition_high_ranks

Topic: combinatorics   Node: deed0b86ce0d

Provenance: helper lemma. AFTD OP-4114, arXiv:2612.30376 Question 6.1 and Sections 4–5. Large-order route from Sections 2–3 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026), with discrete shadow and layer estimates.

Let r be at least five and k its floor half. For any intersecting antichain of sets of sizes at most k with H members of which M have size k, write B for the size of a k-star. Then (k+1)H + (B−M) ≤ (k+1)B.
-/

namespace ARHigh
open Finset

/-- The relative cost of an element below the last layer. -/
lemma price {r k j : ℕ} (hk : 0 < k) (lim : k ≤ r / 2) (hj : j ≤ k) :
    (k + if ¬ j = k then 1 else 0) * r.choose j ≤ r.choose k * k := by
  by_cases eq : j = k
  · subst j
    simp [Nat.mul_comm]
  rw [if_pos eq]
  have mono : ∀ i ≤ k-1, r.choose i ≤ r.choose (k-1) := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      exact (Nat.choose_le_succ_of_lt_half_left (show i < r / 2 by omega)).trans ih
  have adj := Nat.choose_succ_right_eq r (k-1)
  rw [show k-1+1 = k by omega] at adj
  rw [adj,Nat.mul_comm (k+1)]
  exact Nat.mul_le_mul (mono j (by omega)) (by omega)

/-- Extend each member up to size k. Appending the unoccupied k-sets
to the original antichain measures the cost of the occupied sets. -/
lemma cost {r k : ℕ} (hk : 0 < k) (lim : k ≤ r / 2)
    (H : Finset (Finset (Fin r)))
    (hint : (H : Set (Finset (Fin r))).Intersecting)
    (hanti : IsAntichain (· ⊆ ·) (H : Set (Finset (Fin r))))
    (hs : ∀ s ∈ H, s.card ≤ k) :
    H.card*k + (H.filter fun s => ¬ s.card = k).card ≤ (r-1).choose (k-1) * k := by
  classical
  let K := powersetCard k (univ : Finset (Fin r))
  let Y := K.filter fun t => ∃ s ∈ H, s ⊆ t
  let J := K \ Y
  have ysub : Y ⊆ K := filter_subset _ _
  have size {t : Finset (Fin r)} (ht : t ∈ K) : t.card = k := (mem_powersetCard.mp ht).2
  have intersects : (Y : Set (Finset (Fin r))).Intersecting := by
    intro t ht u hu d
    obtain ⟨s,hs',st⟩ := (mem_filter.mp ht).2
    obtain ⟨a,ha,au⟩ := (mem_filter.mp hu).2
    exact hint hs' ha (d.mono st au)
  have uniform : (Y : Set (Finset (Fin r))).Sized k := fun _ ht => size (ysub ht)
  have bound := Finset.erdos_ko_rado intersects uniform lim
  have exact_size {t : Finset (Fin r)} (ht : t ∈ J) : t.card = k := size (mem_sdiff.mp ht).1
  have apart {s t : Finset (Fin r)} (h : s ∈ H) (ht : t ∈ J) (sub : s ⊆ t) : False :=
    (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,s,h,sub⟩)
  have disj : Disjoint H J :=
    disjoint_left.mpr fun _ h ht => apart h ht (fun _ hx => hx)
  have anti : IsAntichain (· ⊆ ·) ((H ∪ J : Finset _) : Set (Finset (Fin r))) := by
    intro s h t ht ne sub
    rcases mem_union.mp h with h|h <;> rcases mem_union.mp ht with ht|ht
    · exact hanti h ht ne sub
    · exact apart h ht sub
    · exact ne (eq_of_subset_of_card_le sub ((hs t ht).trans (exact_size h).ge))
    exact ne (eq_of_subset_of_card_le sub ((exact_size ht).trans (exact_size h).symm).le)
  let f (j : ℕ) := k + if ¬ j = k then 1 else 0
  have le := persuasion_lym_sum_le (univ : Finset (Fin r)) (H ∪ J)
    (fun _ _ => subset_univ _) anti f (r.choose k * k) (by
      intro s h
      rw [card_univ,Fintype.card_fin]
      apply price hk lim
      rcases mem_union.mp h with h|h
      · exact hs _ h
      exact (exact_size h).le)
  have sH : (∑ s ∈ H, f s.card) = H.card*k + (H.filter fun s => ¬ s.card = k).card := by
    unfold f
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole,Nat.cast_id]
  have sJ : (∑ s ∈ J, f s.card) = J.card*k := by
    calc
      _ = ∑ _s ∈ J, k := sum_congr rfl (fun s h => by simp [f,exact_size h])
      _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  have count : J.card + Y.card = r.choose k := by
    have eq : J.card + Y.card = K.card := card_sdiff_add_card_eq_card ysub
    simpa [K,card_powersetCard] using eq
  rw [sum_union disj,sH,sJ,← count,Nat.add_mul] at le
  have last := Nat.mul_le_mul_right k bound
  omega

end ARHigh

theorem anti_ramsey_partition_high_ranks {r : ℕ} (hr : 5 ≤ r)
    (H : Finset (Finset (Fin r)))
    (hint : (H : Set (Finset (Fin r))).Intersecting)
    (hanti : IsAntichain (· ⊆ ·) (H : Set (Finset (Fin r))))
    (hs : ∀ s ∈ H, s.card ≤ r/2) :
    (r/2+1) * H.card + ((r-1).choose ((r+1)/2) - (H.filter fun s => s.card = r/2).card) ≤
      (r/2+1) * (r-1).choose ((r+1)/2) := by
  have hk : 0 < r/2 := by omega
  have h := ARHigh.cost (r := r) (k := r/2) hk le_rfl H hint hanti hs
  have split := Finset.card_filter_add_card_filter_not (s := H) (fun s => s.card = r/2)
  have symm := Nat.choose_symm_of_eq_add (show r-1 = (r/2-1) + (r+1)/2 by omega)
  rw [symm] at h
  have covered : H.card ≤ (r-1).choose ((r+1)/2) :=
    Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans h) hk
  rw [Nat.mul_comm (r/2+1) H.card,Nat.mul_comm (r/2+1),Nat.mul_add,Nat.mul_add,
    Nat.mul_one,Nat.mul_one]
  omega
