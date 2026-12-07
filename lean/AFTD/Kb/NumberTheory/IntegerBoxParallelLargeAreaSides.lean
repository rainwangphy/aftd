import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntegerBoxParallelNonaxisGap
import AFTD.Kb.NumberTheory.IntegerBoxParallelLargeVerticalSide

/-!
# integer_box_parallel_large_area_sides

Topic: elementary_number_theory   Node: 11a4ce01e0a6

Provenance: helper lemma. arXiv:2610.16562, Conjecture 1 (supporting geometry)

Two distinct parallel lattice chords with area above the square area minus its side lie on opposite sides, and the first chord spans its side.
-/

theorem integer_box_parallel_large_area_sides
    (L ax ay bx byv cx cy dx dy : ℤ)
    (hL : 1 ≤ L)
    (hax : 0 ≤ ax ∧ ax ≤ L) (hay : 0 ≤ ay ∧ ay ≤ L)
    (hbx : 0 ≤ bx ∧ bx ≤ L) (hby : 0 ≤ byv ∧ byv ≤ L)
    (hcx : 0 ≤ cx ∧ cx ≤ L) (hcy : 0 ≤ cy ∧ cy ≤ L)
    (hdx : 0 ≤ dx ∧ dx ≤ L) (hdy : 0 ≤ dy ∧ dy ≤ L)
    (hcd : cx ≠ dx ∨ cy ≠ dy)
    (hparallel : (bx-ax)*(dy-cy) = (byv-ay)*(dx-cx))
    (hlarge : L^2-L < |(bx-ax)*(cy-ay)-(byv-ay)*(cx-ax)|) :
    (ax=bx ∧ (ax=0 ∨ ax=L) ∧ |ay-byv|=L ∧ cx=L-ax ∧ dx=L-ax) ∨
    (ay=byv ∧ (ay=0 ∨ ay=L) ∧ |ax-bx|=L ∧ cy=L-ay ∧ dy=L-ay) := by
  have haxis : ax=bx ∨ ay=byv := by
    by_contra! hn
    have h := integer_box_parallel_nonaxis_gap L ax ay bx byv cx cy dx dy
      (by omega) hax hay hbx hby hcx hcy hdx hdy hn.1 hn.2 hcd hparallel
    omega
  rcases haxis with hx | hy
  · left
    exact ⟨hx,integer_box_parallel_large_vertical_side L ax ay bx byv cx cy dx dy
      hL hax hay hbx hby hcx hcy hdx hdy hx hparallel hlarge⟩
  · right
    have hlarge' : L^2-L < |(byv-ay)*(cx-ax)-(bx-ax)*(cy-ay)| := by
      have he : (byv-ay)*(cx-ax)-(bx-ax)*(cy-ay) =
          -((bx-ax)*(cy-ay)-(byv-ay)*(cx-ax)) := by ring
      rw [he,abs_neg]
      exact hlarge
    exact ⟨hy,integer_box_parallel_large_vertical_side L ay ax byv bx cy cx dy dx
      hL hay hax hby hbx hcy hcx hdy hdx hy hparallel.symm hlarge'⟩
