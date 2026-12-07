import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntegerBoxParallelChordsOrientedGap
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# integer_box_parallel_nonaxis_gap

Topic: elementary_number_theory   Node: 72b795874c5d

Provenance: helper lemma. arXiv:2610.16562, Conjecture 1 (supporting geometry)

Reflection invariance extends the non-axis parallel-chord area gap to all coordinate orientations.
-/

theorem integer_box_parallel_nonaxis_gap
    (L ax ay bx byv cx cy dx dy : ℤ)
    (hL : 0 ≤ L)
    (hax : 0 ≤ ax ∧ ax ≤ L) (hay : 0 ≤ ay ∧ ay ≤ L)
    (hbx : 0 ≤ bx ∧ bx ≤ L) (hby : 0 ≤ byv ∧ byv ≤ L)
    (hcx : 0 ≤ cx ∧ cx ≤ L) (hcy : 0 ≤ cy ∧ cy ≤ L)
    (hdx : 0 ≤ dx ∧ dx ≤ L) (hdy : 0 ≤ dy ∧ dy ≤ L)
    (hx : ax ≠ bx) (hy : ay ≠ byv)
    (hcd : cx ≠ dx ∨ cy ≠ dy)
    (hparallel : (bx-ax)*(dy-cy) = (byv-ay)*(dx-cx)) :
    |(bx-ax)*(cy-ay)-(byv-ay)*(cx-ax)| ≤ L^2-L := by
  let X (z : ℤ) := if ax < bx then z else L-z
  let Y (z : ℤ) := if ay < byv then z else L-z
  have hXbox (z : ℤ) (hz : 0 ≤ z ∧ z ≤ L) : 0 ≤ X z ∧ X z ≤ L := by
    dsimp [X]; split_ifs <;> omega
  have hYbox (z : ℤ) (hz : 0 ≤ z ∧ z ≤ L) : 0 ≤ Y z ∧ Y z ≤ L := by
    dsimp [Y]; split_ifs <;> omega
  have hXi : Function.Injective X := by
    intro v w hvw
    dsimp [X] at hvw
    split_ifs at hvw <;> omega
  have hYi : Function.Injective Y := by
    intro v w hvw
    dsimp [Y] at hvw
    split_ifs at hvw <;> omega
  have hP : 1 ≤ X bx-X ax := by dsimp [X]; split_ifs <;> omega
  have hQ : 1 ≤ Y byv-Y ay := by dsimp [Y]; split_ifs <;> omega
  have hp : (X bx-X ax)*(Y dy-Y cy) = (Y byv-Y ay)*(X dx-X cx) := by
    dsimp [X,Y]
    split_ifs <;> nlinarith [hparallel]
  have hneq : X cx ≠ X dx ∨ Y cy ≠ Y dy := by
    by_contra! hn
    exact hcd.elim (fun h => h (hXi hn.1)) (fun h => h (hYi hn.2))
  have hR : X cx ≠ X dx := by
    intro he
    have he2 : Y cy = Y dy := by nlinarith [hp]
    exact hneq.elim (fun h => h he) (fun h => h he2)
  have harea : |(X bx-X ax)*(Y cy-Y ay)-(Y byv-Y ay)*(X cx-X ax)| =
       |(bx-ax)*(cy-ay)-(byv-ay)*(cx-ax)| := by
    dsimp [X,Y]
    by_cases hx' : ax < bx <;> by_cases hy' : ay < byv
    · simp [hx',hy']
    · simp only [if_pos hx', if_neg hy']
      have he : (bx-ax)*((L-cy)-(L-ay))-((L-byv)-(L-ay))*(cx-ax) =
          -((bx-ax)*(cy-ay)-(byv-ay)*(cx-ax)) := by ring
      rw [he,abs_neg]
    · simp only [if_neg hx', if_pos hy']
      have he : ((L-bx)-(L-ax))*(cy-ay)-(byv-ay)*((L-cx)-(L-ax)) =
          -((bx-ax)*(cy-ay)-(byv-ay)*(cx-ax)) := by ring
      rw [he,abs_neg]
    · simp only [if_neg hx', if_neg hy']
      congr 1 <;> ring
  rw [← harea]
  by_cases hc : X cx < X dx
  · have hs : Y cy < Y dy := by
      have hp0 : 0 < (Y byv-Y ay)*(X dx-X cx) := mul_pos (by omega) (by omega)
      nlinarith [hp]
    have H := integer_box_parallel_chords_oriented_gap L (X ax) (Y ay) (X cx) (Y cy)
      (X bx-X ax) (Y byv-Y ay) (X dx-X cx) (Y dy-Y cy)
      hL hP hQ (by omega) (by omega)
      (hXbox ax hax).1 (hYbox ay hay).1 (hXbox cx hcx).1 (hYbox cy hcy).1
      (by have := (hXbox bx hbx).2; omega)
      (by have := (hYbox byv hby).2; omega)
      (by have := (hXbox dx hdx).2; omega)
      (by have := (hYbox dy hdy).2; omega) hp
    have hid : (Y byv-Y ay)*(X cx-X ax)-(X bx-X ax)*(Y cy-Y ay) =
        -((X bx-X ax)*(Y cy-Y ay)-(Y byv-Y ay)*(X cx-X ax)) := by ring
    rw [hid,abs_neg] at H
    exact H
  · have hc' : X dx < X cx := by omega
    have hs : Y dy < Y cy := by
      have hp0 : 0 < (Y byv-Y ay)*(X cx-X dx) := mul_pos (by omega) (by omega)
      nlinarith [hp]
    have hp' : (X bx-X ax)*(Y cy-Y dy) = (Y byv-Y ay)*(X cx-X dx) := by nlinarith [hp]
    have H := integer_box_parallel_chords_oriented_gap L (X ax) (Y ay) (X dx) (Y dy)
      (X bx-X ax) (Y byv-Y ay) (X cx-X dx) (Y cy-Y dy)
      hL hP hQ (by omega) (by omega)
      (hXbox ax hax).1 (hYbox ay hay).1 (hXbox dx hdx).1 (hYbox dy hdy).1
      (by have := (hXbox bx hbx).2; omega)
      (by have := (hYbox byv hby).2; omega)
      (by have := (hXbox cx hcx).2; omega)
      (by have := (hYbox cy hcy).2; omega) hp'
    have hid : (Y byv-Y ay)*(X dx-X ax)-(X bx-X ax)*(Y dy-Y ay) =
        -((X bx-X ax)*(Y cy-Y ay)-(Y byv-Y ay)*(X cx-X ax)) := by
      calc
        _ = -((X bx-X ax)*(Y cy-Y ay)-(Y byv-Y ay)*(X cx-X ax)) -
          ((X bx-X ax)*(Y dy-Y cy)-(Y byv-Y ay)*(X dx-X cx)) := by ring
        _ = _ := by rw [hp]; ring
    rw [hid,abs_neg] at H
    exact H
