import AFTD.Prelude

/-!
# hypercube_coordinate_section_antipodal_distance

Topic: combinatorics   Node: e7bdf5be300f

Provenance: helper lemma. arXiv:2309.06222, Section 4

For any coordinate (r+1)-subcube with free coordinates I, the Hamming distance between any two points x, y agreeing outside I is at most r+1; it equals r+1 if and only if x and y differ on all coordinates of I, and is at most r if and only if they agree on at least one coordinate of I.
-/

/-- On a coordinate (r+1)-subcube, the Hamming distance between any two vertices is at most r+1, equal to r+1 precisely for opposite vertices (complements on the free coordinates), and at most r otherwise. -/
theorem hypercube_coordinate_section_antipodal_distance (n r : ℕ)
    (I : Finset (Fin n)) (v : Fin n → Bool) (hI : I.card = r + 1)
    (x y : Fin n → Bool)
    (hx : ∀ j, j ∉ I → x j = v j) (hy : ∀ j, j ∉ I → y j = v j) :
    hammingDist x y ≤ r + 1 ∧
    (hammingDist x y = r + 1 ↔ ∀ j ∈ I, x j ≠ y j) ∧
    (hammingDist x y ≤ r ↔ ∃ j ∈ I, x j = y j) := by
  let D : Finset (Fin n) := Finset.univ.filter (fun j => x j ≠ y j)
  have hD : hammingDist x y = D.card := rfl
  have hDI : D ⊆ I := by
    intro j hj
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hjI
    rw [hx j hjI, hy j hjI] at hj
    exact hj rfl
  have hle : hammingDist x y ≤ r + 1 := by
    rw [hD, ← hI]
    exact Finset.card_le_card hDI
  have heq : hammingDist x y = r + 1 ↔ ∀ j ∈ I, x j ≠ y j := by
    constructor
    · intro h e heI
      have hcard : D.card = I.card := by
        rw [← hD, h, hI]
      have hDE : D = I := Finset.eq_of_subset_of_card_le hDI (by omega)
      have heD : e ∈ D := by rw [hDE]; exact heI
      simpa [D] using heD
    · intro hall
      have hID : I ⊆ D := by
        intro j hj
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hall j hj
      have hDE : D = I := Finset.Subset.antisymm hDI hID
      rw [hD, hDE, hI]
  have hlt : hammingDist x y ≤ r ↔ hammingDist x y ≠ r + 1 := by
    omega
  have hne : hammingDist x y ≠ r + 1 ↔ ∃ j ∈ I, x j = y j := by
    rw [show (hammingDist x y ≠ r + 1) ↔ ¬ (hammingDist x y = r + 1) from Iff.rfl, heq]
    constructor
    · intro h
      by_contra hno
      apply h
      intro j hj
      intro hxy
      exact hno ⟨j, hj, hxy⟩
    · rintro ⟨j, hj, hxy⟩ hall
      exact (hall j hj) hxy
  refine ⟨hle, heq, ?_⟩
  rw [hlt, hne]
