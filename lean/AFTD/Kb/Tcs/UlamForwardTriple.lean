import AFTD.Prelude

/-!
# ulam_forward_triple

Topic: combinatorics   Node: 08a8bc5abd62

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276, Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/kernel-4048.md

For finite sets E and I with |E| ≤ m and |I| greater than (m+1) raised to m(r+1)+1, suppose every ordered pair of distinct elements of I receives a color in E under f. Then there are distinct h,j in I and more than r intermediate indices i in I distinct from h and j with f(h,i)=f(i,j)=f(h,j).
-/

set_option maxHeartbeats 1150000
namespace UKernelColor

private theorem sequence {α β : Type} (m : ℕ) (E : Finset β) (size : E.card ≤ m)
    (f : α → α → β) (k : ℕ) (I : Finset α) (big : (m+1)^k < I.card)
    (valid : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → f a b ∈ E) :
    ∃ j ∈ I, ∃ A ⊆ I, j ∉ A ∧ A.card = k ∧
      ∀ U ⊆ A, U.Nonempty → ∃ h ∈ U, ∀ i ∈ U, h ≠ i → f h i = f h j := by
  classical
  induction k generalizing I with
  | zero =>
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt big)
    refine ⟨j, hj, ∅, Finset.empty_subset _, by simp, rfl, ?_⟩
    rintro U hU ⟨i, hi⟩
    exact (Finset.notMem_empty i (hU hi)).elim
  | succ k ih =>
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt big)
    have hsize : E.card * (m+1)^k < (I.erase x).card := by
      have hp : 0 < (m+1)^k := pow_pos (Nat.succ_pos _) _
      have hle := Nat.mul_le_mul_right ((m+1)^k) size
      rw [pow_succ', add_mul, one_mul] at big
      rw [Finset.card_erase_of_mem hx]
      omega
    have hcol : ∀ i ∈ I.erase x, f x i ∈ E := by
      intro i hi
      obtain ⟨hne, hi'⟩ := Finset.mem_erase.mp hi
      exact valid x hx i hi' hne.symm
    obtain ⟨c, _, hc⟩ :=
      Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hcol hsize
    let S := (I.erase x).filter (fun i => f x i = c)
    have hs : S ⊆ I :=
      (Finset.filter_subset (fun i => f x i = c) (I.erase x)).trans (Finset.erase_subset x I)
    have nx : x ∉ S := by simp [S]
    obtain ⟨j, hj, A, hA, nj, ca, first⟩ :=
      ih S hc (fun a ha b hb => valid a (hs ha) b (hs hb))
    have nxa : x ∉ A := fun ha => nx (hA ha)
    have jx : j ≠ x := fun h => nx (h ▸ hj)
    refine ⟨j, hs hj, insert x A, Finset.insert_subset hx (hA.trans hs),
      by simp [jx, nj], by rw [Finset.card_insert_of_notMem nxa, ca], ?_⟩
    intro U hU hu
    by_cases xu : x ∈ U
    · refine ⟨x, xu, ?_⟩
      intro i hi hxi
      have si := hA ((Finset.mem_insert.mp (hU hi)).resolve_left hxi.symm)
      exact (Finset.mem_filter.mp si).2.trans (Finset.mem_filter.mp hj).2.symm
    · refine first U ?_ hu
      intro i hi
      exact (Finset.mem_insert.mp (hU hi)).resolve_left (fun h => xu (h ▸ hi))

end UKernelColor

theorem ulam_forward_triple {α β : Type} (m r : ℕ) (E : Finset β) (size : E.card ≤ m)
    (I : Finset α) (big : (m+1)^(m*(r+1)+1) < I.card) (f : α → α → β)
    (valid : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → f a b ∈ E) :
    ∃ h ∈ I, ∃ j ∈ I, h ≠ j ∧ ∃ B ⊆ I, r < B.card ∧
      ∀ i ∈ B, h ≠ i ∧ i ≠ j ∧ f h i = f h j ∧ f i j = f h j := by
  classical
  obtain ⟨j, hj, A, hA, nj, ca, first⟩ :=
    UKernelColor.sequence m E size f _ I big valid
  have ne : ∀ i ∈ A, i ≠ j := fun i hi h => nj (h ▸ hi)
  have col : ∀ i ∈ A, (fun a => f a j) i ∈ E :=
    fun i hi => valid i (hA hi) j hj (ne i hi)
  have hsize : E.card * (r+1) < A.card := by
    rw [ca]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right (r+1) size)
  obtain ⟨c, _, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun i => f i j) col hsize
  let U := A.filter (fun i => f i j = c)
  have hU : U ⊆ A := Finset.filter_subset _ _
  have cu : r+1 < U.card := hc
  obtain ⟨h, hh, mono⟩ := first U hU (Finset.card_pos.mp (Nat.zero_lt_of_lt cu))
  refine ⟨h, hA (hU hh), j, hj, ne h (hU hh), U.erase h,
    (Finset.erase_subset _ _).trans (hU.trans hA), ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hh]
    omega
  · intro i hi
    obtain ⟨ih, iu⟩ := Finset.mem_erase.mp hi
    exact ⟨ih.symm, ne i (hU iu), mono i iu ih.symm,
      (Finset.mem_filter.mp iu).2.trans (Finset.mem_filter.mp hh).2.symm⟩
