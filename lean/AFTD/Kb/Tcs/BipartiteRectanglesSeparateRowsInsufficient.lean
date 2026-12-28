import AFTD.Prelude

/-!
# bipartite_rectangles_separate_rows_insufficient

Topic: graphs   Node: 589b7c2dc5ee

Provenance: original. Related work: OP-3897, arXiv:2612.27174 §4 uses a partition for switches but allows pairs on the same side. Tests a stronger crossing requirement proposed in this campaign. No change to the source theorem.

There is a 12 by 6 Boolean matrix with exactly three true entries per row and six per column. For each row separately its six cells can be paired by an involution with opposite bits, with a partner row constant on each pair across the split of rows zero through five versus six through eleven making that pair an alternating rectangle. No complete partition into alternating rectangles crosses this split in every rectangle. There is a complete partition crossing the split by the values in column two. A complete partition is represented by row and column partner involutions at each cell, each flipping the bit and preserving the other partner index.
-/

namespace RectanglesSeparateRows

def data : Fin 12 → Fin 6 → Bool :=
  ![![true, true, true, false, false, false],
    ![true, true, true, false, false, false],
    ![true, true, false, true, false, false],
    ![false, false, false, true, true, true],
    ![true, false, false, false, true, true],
    ![false, true, false, false, true, true],
    ![false, false, true, true, true, false],
    ![false, false, true, true, false, true],
    ![false, false, true, true, false, true],
    ![false, false, true, true, true, false],
    ![true, true, false, false, false, true],
    ![true, true, false, false, true, false]]

/-- Independently chosen rectangles for each of the twelve rows. -/
def localRow : Fin 12 → Fin 6 → Fin 12 :=
  ![![6, 6, 10, 6, 6, 10],
    ![6, 6, 10, 6, 6, 10],
    ![6, 6, 6, 10, 6, 10],
    ![10, 10, 6, 10, 10, 6],
    ![6, 10, 6, 6, 10, 6],
    ![10, 6, 6, 6, 10, 6],
    ![2, 0, 2, 4, 0, 4],
    ![2, 0, 2, 4, 4, 0],
    ![2, 0, 2, 4, 4, 0],
    ![2, 0, 2, 4, 0, 4],
    ![3, 3, 0, 3, 3, 0],
    ![3, 3, 0, 3, 0, 3]]

def localCol : Fin 12 → Fin 6 → Fin 6 :=
  ![![3, 4, 5, 0, 1, 2],
    ![3, 4, 5, 0, 1, 2],
    ![2, 4, 0, 5, 1, 3],
    ![3, 4, 5, 0, 1, 2],
    ![2, 4, 0, 5, 1, 3],
    ![4, 2, 1, 5, 0, 3],
    ![2, 4, 0, 5, 1, 3],
    ![2, 5, 0, 4, 3, 1],
    ![2, 5, 0, 4, 3, 1],
    ![2, 4, 0, 5, 1, 3],
    ![3, 4, 5, 0, 1, 2],
    ![3, 5, 4, 0, 2, 1]]

/-- A simultaneous tiling across the bisection given by column 2. -/
def otherRow : Fin 12 → Fin 6 → Fin 12 :=
  ![![5, 3, 2, 2, 5, 3],
    ![3, 4, 11, 3, 11, 4],
    ![9, 8, 0, 0, 9, 8],
    ![1, 0, 7, 1, 7, 0],
    ![6, 1, 6, 8, 8, 1],
    ![0, 6, 9, 6, 0, 9],
    ![4, 5, 4, 5, 10, 10],
    ![11, 11, 3, 11, 3, 11],
    ![10, 2, 10, 4, 4, 2],
    ![2, 10, 5, 10, 2, 5],
    ![8, 9, 8, 9, 6, 6],
    ![7, 7, 1, 7, 1, 7]]

def otherCol : Fin 12 → Fin 6 → Fin 6 :=
  ![![4, 5, 3, 2, 0, 1],
    ![3, 5, 4, 0, 2, 1],
    ![4, 5, 3, 2, 0, 1],
    ![3, 5, 4, 0, 2, 1],
    ![2, 5, 0, 4, 3, 1],
    ![4, 3, 5, 1, 0, 2],
    ![2, 3, 0, 1, 5, 4],
    ![5, 3, 4, 1, 2, 0],
    ![2, 5, 0, 4, 3, 1],
    ![4, 3, 5, 1, 0, 2],
    ![2, 3, 0, 1, 5, 4],
    ![5, 3, 4, 1, 2, 0]]

set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

/-- A diagonal move can be undone by the row partner at its destination
if only the starting row is to be recovered. -/
theorem obstruction :
    ¬ ∃ (r : Fin 12 → Fin 6 → Fin 12) (c : Fin 12 → Fin 6 → Fin 6), ∀ i j,
      r (r i j) j = i ∧ c i (c i j) = j ∧
      r i (c i j) = r i j ∧ c (r i j) j = c i j ∧
      data (r i j) j ≠ data i j ∧ data i (c i j) ≠ data i j ∧
      (i.val < 6 ↔ 6 ≤ (r i j).val) := by
  rintro ⟨r, c, tiles⟩
  have force (i : Fin 12) (j : Fin 6)
      (choices : ∀ (x : Fin 12) (y : Fin 6),
        (i.val < 6 ↔ 6 ≤ x.val) →
        data x j ≠ data i j → data i y ≠ data i j → data x y ≠ data i y →
        (x = 10 ∧ y = 5) ∨ (x = 11 ∧ y = 4)) :
      r 10 5 = i ∨ r 11 4 = i := by
    obtain ⟨_, _, same, _, vr, vc, cross⟩ := tiles i j
    have other := (tiles i (c i j)).2.2.2.2.1
    have back := (tiles i (c i j)).1
    rw [same] at other back
    rcases choices (r i j) (c i j) cross vr vc other with ⟨hr, hc⟩ | ⟨hr, hc⟩
    · rw [hr, hc] at back
      exact Or.inl back
    · rw [hr, hc] at back
      exact Or.inr back
  have h0 := force 0 2 (by decide +kernel)
  have h1 := force 1 2 (by decide +kernel)
  have h2 := force 2 3 (by decide +kernel)
  have impossible : ∀ x y : Fin 12, (x = 0 ∨ y = 0) → (x = 1 ∨ y = 1) →
      (x = 2 ∨ y = 2) → False := by decide +kernel
  exact impossible (r 10 5) (r 11 4) h0 h1 h2

end RectanglesSeparateRows

open RectanglesSeparateRows in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3200000 in
theorem bipartite_rectangles_separate_rows_insufficient :
    ∃ A : Fin 12 → Fin 6 → Bool,
      (∀ i, 2 * (Finset.univ.filter (fun j => A i j = true)).card = 6) ∧
      (∀ j, 2 * (Finset.univ.filter (fun i => A i j = true)).card = 12) ∧
      (∀ i, ∃ (r : Fin 6 → Fin 12) (c : Fin 6 → Fin 6), ∀ j,
        c (c j) = j ∧ r (c j) = r j ∧
        A (r j) j ≠ A i j ∧ A i (c j) ≠ A i j ∧ A (r j) (c j) = A i j ∧
        (i.val < 6 ↔ 6 ≤ (r j).val)) ∧
      (¬ ∃ (r : Fin 12 → Fin 6 → Fin 12) (c : Fin 12 → Fin 6 → Fin 6), ∀ i j,
        r (r i j) j = i ∧ c i (c i j) = j ∧
        r i (c i j) = r i j ∧ c (r i j) j = c i j ∧
        A (r i j) j ≠ A i j ∧ A i (c i j) ≠ A i j ∧
        (i.val < 6 ↔ 6 ≤ (r i j).val)) ∧
      (∃ (r : Fin 12 → Fin 6 → Fin 12) (c : Fin 12 → Fin 6 → Fin 6), ∀ i j,
        r (r i j) j = i ∧ c i (c i j) = j ∧
        r i (c i j) = r i j ∧ c (r i j) j = c i j ∧
        A (r i j) j ≠ A i j ∧ A i (c i j) ≠ A i j ∧
        A (r i j) 2 ≠ A i 2) := by
  refine ⟨RectanglesSeparateRows.data, ?_, ?_, ?_, RectanglesSeparateRows.obstruction, RectanglesSeparateRows.otherRow, RectanglesSeparateRows.otherCol, ?_⟩
  · decide +kernel
  · decide +kernel
  · have rows : ∀ (i : Fin 12) (j : Fin 6),
        RectanglesSeparateRows.localCol i (RectanglesSeparateRows.localCol i j) = j ∧ RectanglesSeparateRows.localRow i (RectanglesSeparateRows.localCol i j) = RectanglesSeparateRows.localRow i j ∧
        RectanglesSeparateRows.data (RectanglesSeparateRows.localRow i j) j ≠ RectanglesSeparateRows.data i j ∧ RectanglesSeparateRows.data i (RectanglesSeparateRows.localCol i j) ≠ RectanglesSeparateRows.data i j ∧
        RectanglesSeparateRows.data (RectanglesSeparateRows.localRow i j) (RectanglesSeparateRows.localCol i j) = RectanglesSeparateRows.data i j ∧
        (i.val < 6 ↔ 6 ≤ (RectanglesSeparateRows.localRow i j).val) := by decide +kernel
    exact fun i => ⟨RectanglesSeparateRows.localRow i, RectanglesSeparateRows.localCol i, rows i⟩
  · decide +kernel
