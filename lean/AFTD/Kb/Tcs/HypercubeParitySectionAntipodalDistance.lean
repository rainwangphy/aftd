import AFTD.Prelude

/-!
# hypercube_parity_section_antipodal_distance

Topic: combinatorics   Node: a473af58c1b7

Provenance: helper lemma. arXiv:2309.06222, Non-Example 7.4

For all natural numbers n and r where r is even, for every subset I of Fin n of cardinality r + 2, for every vector v : Fin n → Bool and boolean p : Bool, and for all vertices x, y : Fin n → Bool that agree with v on all coordinates outside I and have parity bit p on I (meaning the boolean condition that the number of true coordinates on I is even equals p), the Hamming distance hammingDist x y is an even integer at most r + 2, equals r + 2 if and only if x and y differ on all coordinates of I, and is at most r if and only if there exists some j in I such that x j = y j.
-/

/-- On a parity class of a coordinate (r+2)-subcube with even r, the Hamming distance between any two vertices is even and at most r+2, equal to r+2 precisely for opposite vertices, and at most r otherwise. -/
theorem hypercube_parity_section_antipodal_distance (n r : ℕ) (hr : Even r)
    (I : Finset (Fin n)) (v : Fin n → Bool) (p : Bool) (hI : I.card = r + 2)
    (x y : Fin n → Bool)
    (hx : (∀ j, j ∉ I → x j = v j) ∧ decide (Even (I.filter (fun j => x j)).card) = p)
    (hy : (∀ j, j ∉ I → y j = v j) ∧ decide (Even (I.filter (fun j => y j)).card) = p) :
    hammingDist x y ≤ r + 2 ∧
    Even (hammingDist x y) ∧
    (hammingDist x y = r + 2 ↔ ∀ j ∈ I, x j ≠ y j) ∧
    (hammingDist x y ≤ r ↔ ∃ j ∈ I, x j = y j) := by
  have h_set : (Finset.univ.filter (fun j => x j ≠ y j)) = I.filter (fun j => x j ≠ y j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hneq
      refine ⟨?_, hneq⟩
      by_contra hj
      have : x j = y j := by rw [hx.1 j hj, hy.1 j hj]
      exact hneq this
    · intro ⟨hj, hneq⟩
      exact hneq
  have hd_eq : hammingDist x y = (I.filter (fun j => x j ≠ y j)).card := by
    change (Finset.univ.filter (fun j => x j ≠ y j)).card = _
    rw [h_set]
  have h_le : hammingDist x y ≤ r + 2 := by
    rw [hd_eq, ← hI]
    exact Finset.card_le_card (Finset.filter_subset _ I)
  have h_decomp : I.filter (fun j => x j ≠ y j) =
      (I.filter (fun j => x j) \ I.filter (fun j => y j)) ∪
      (I.filter (fun j => y j) \ I.filter (fun j => x j)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    cases x j <;> cases y j <;> simp
  have h_parity_eq : Even (I.filter (fun j => x j)).card ↔ Even (I.filter (fun j => y j)).card := by
    have h_dec : decide (Even (I.filter (fun j => x j)).card) = decide (Even (I.filter (fun j => y j)).card) := by
      rw [hx.2, hy.2]
    exact decide_eq_decide.mp h_dec
  have h_even : Even (hammingDist x y) := by
    rw [hd_eq, h_decomp]
    set s := I.filter (fun j => x j)
    set t := I.filter (fun j => y j)
    have H : ((s \ t) ∪ (t \ s)).card + 2 * (s ∩ t).card = s.card + t.card := by
      have hs : s.card = (s \ t).card + (s ∩ t).card := by
        have h := Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter s t)
        rw [Finset.sdiff_union_inter] at h
        exact h
      have ht : t.card = (t \ s).card + (s ∩ t).card := by
        have h := Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter t s)
        rw [Finset.sdiff_union_inter, Finset.inter_comm] at h
        exact h
      have hu : ((s \ t) ∪ (t \ s)).card = (s \ t).card + (t \ s).card :=
        Finset.card_union_of_disjoint disjoint_sdiff_sdiff
      omega
    have h_add : Even (s.card + t.card) := Nat.even_add.mpr h_parity_eq
    have h_lhs : Even (((s \ t) ∪ (t \ s)).card + 2 * (s ∩ t).card) := by
      rw [H]
      exact h_add
    rw [Nat.even_add] at h_lhs
    simpa using h_lhs
  have h_eq_iff : hammingDist x y = r + 2 ↔ ∀ j ∈ I, x j ≠ y j := by
    rw [hd_eq, ← hI]
    rw [← Finset.filter_eq_self]
    constructor
    · intro h
      exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ I) (by omega)
    · intro h
      rw [h]
  have h_le_iff : hammingDist x y ≤ r ↔ ∃ j ∈ I, x j = y j := by
    have h_not : hammingDist x y ≤ r ↔ ¬ (hammingDist x y = r + 2) := by
      rcases hr with ⟨kr, rfl⟩
      rcases h_even with ⟨kd, hkd⟩
      omega
    rw [h_not, h_eq_iff]
    simp
  exact ⟨h_le, h_even, h_eq_iff, h_le_iff⟩
