import AFTD.Prelude
import AFTD.Kb.NumberTheory.MinCumulativeArcDispersion
import AFTD.Kb.NumberTheory.CumulativeArcDispersion
import AFTD.Kb.NumberTheory.StageArcDispersion
import AFTD.Kb.NumberTheory.CircularArcLengths

/-!
# fibonacci_cumulative_arc_dispersion_four

Topic: elementary_number_theory   Node: 24504c2785f0

Provenance: helper lemma. arXiv:2611.40197 Sec. 9, Open question 3

The minimal cumulative circular arc-length dispersion min_cumulative_arc_dispersion (Nat.fib 4) equals cumulative_arc_dispersion (Nat.fib 4) (Nat.fib 3).
-/

private lemma fib_four_s3_2_1 : stage_arc_dispersion 3 (2 : ZMod 3) 1 = 3 := by
  unfold stage_arc_dispersion circular_arc_lengths
  rw [Finset.range_one, Finset.image_singleton]
  rw [show ((↑(0:ℕ) : ZMod 3) * 2).val = 0 by
       rw [show ((0:ℕ) : ZMod 3) * 2 = ((2*0 : ℕ) : ZMod 3) by push_cast; ring, ZMod.val_natCast]]
  dsimp only
  rw [Finset.sort_singleton]
  norm_num

private lemma fib_four_s3_2_2 : stage_arc_dispersion 3 (2 : ZMod 3) 2 = 1 := by
  unfold stage_arc_dispersion circular_arc_lengths
  rw [show Finset.range 2 = ({0,1} : Finset ℕ) by decide]
  rw [show ({0,1} : Finset ℕ) = insert 0 (insert 1 ∅) from rfl]
  rw [Finset.image_insert, Finset.image_insert, Finset.image_empty]
  rw [show ((↑(0:ℕ) : ZMod 3) * 2).val = 0 by
       rw [show ((0:ℕ) : ZMod 3) * 2 = ((2*0 : ℕ) : ZMod 3) by push_cast; ring, ZMod.val_natCast]]
  rw [show ((↑(1:ℕ) : ZMod 3) * 2).val = 2 by
       rw [show ((1:ℕ) : ZMod 3) * 2 = ((2*1 : ℕ) : ZMod 3) by push_cast; ring, ZMod.val_natCast]]
  dsimp only
  rw [show (insert (0:ℕ) (insert 2 ∅)) = ({0,2} : Finset ℕ) from rfl]
  have hsort : ({0,2} : Finset ℕ).sort (· ≤ ·) = [0,2] := by
    have h : [0,2].toFinset = ({0,2} : Finset ℕ) := rfl
    rw [← h]
    exact (List.toFinset_sort (r := (· ≤ ·)) (by decide)).mpr (by decide)
  rw [hsort]
  decide

private lemma fib_four_s3_2_3 : stage_arc_dispersion 3 (2 : ZMod 3) 3 = 0 := by
  unfold stage_arc_dispersion circular_arc_lengths
  rw [show Finset.range 3 = ({0,1,2} : Finset ℕ) by decide]
  rw [show ({0,1,2} : Finset ℕ) = insert 0 (insert 1 (insert 2 ∅)) from rfl]
  rw [Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_empty]
  rw [show ((↑(0:ℕ) : ZMod 3) * 2).val = 0 by
       rw [show ((0:ℕ) : ZMod 3) * 2 = ((2*0 : ℕ) : ZMod 3) by push_cast; ring, ZMod.val_natCast]]
  rw [show ((↑(1:ℕ) : ZMod 3) * 2).val = 2 by
       rw [show ((1:ℕ) : ZMod 3) * 2 = ((2*1 : ℕ) : ZMod 3) by push_cast; ring, ZMod.val_natCast]]
  rw [show ((↑(2:ℕ) : ZMod 3) * 2).val = 1 by
       rw [show ((2:ℕ) : ZMod 3) * 2 = ((2*2 : ℕ) : ZMod 3) by push_cast; ring, ZMod.val_natCast]]
  dsimp only
  rw [show (insert (0:ℕ) (insert 2 (insert 1 ∅))) = ({0,1,2} : Finset ℕ) from by decide]
  have hsort : ({0,1,2} : Finset ℕ).sort (· ≤ ·) = [0,1,2] := by
    have h : [0,1,2].toFinset = ({0,1,2} : Finset ℕ) := rfl
    rw [← h]
    exact (List.toFinset_sort (r := (· ≤ ·)) (by decide)).mpr (by decide)
  rw [hsort]
  decide

private lemma fib_four_s3_1_1 : stage_arc_dispersion 3 (1 : ZMod 3) 1 = 3 := by
  unfold stage_arc_dispersion circular_arc_lengths
  rw [Finset.range_one, Finset.image_singleton]
  rw [show ((↑(0:ℕ) : ZMod 3) * 1).val = 0 by
       rw [show ((0:ℕ) : ZMod 3) * 1 = ((1*0 : ℕ) : ZMod 3) by push_cast; ring, ZMod.val_natCast]]
  dsimp only
  rw [Finset.sort_singleton]
  norm_num

private lemma fib_four_s3_1_2 : stage_arc_dispersion 3 (1 : ZMod 3) 2 = 1 := by
  unfold stage_arc_dispersion circular_arc_lengths
  rw [show Finset.range 2 = ({0,1} : Finset ℕ) by decide]
  rw [show ({0,1} : Finset ℕ) = insert 0 (insert 1 ∅) from rfl]
  rw [Finset.image_insert, Finset.image_insert, Finset.image_empty]
  rw [show ((↑(0:ℕ) : ZMod 3) * 1).val = 0 by
       rw [show ((0:ℕ) : ZMod 3) * 1 = ((1*0 : ℕ) : ZMod 3) by push_cast; ring, ZMod.val_natCast]]
  rw [show ((↑(1:ℕ) : ZMod 3) * 1).val = 1 by
       rw [show ((1:ℕ) : ZMod 3) * 1 = ((1*1 : ℕ) : ZMod 3) by push_cast; ring, ZMod.val_natCast]]
  dsimp only
  rw [show (insert (0:ℕ) (insert 1 ∅)) = ({0,1} : Finset ℕ) from rfl]
  have hsort : ({0,1} : Finset ℕ).sort (· ≤ ·) = [0,1] := by
    have h : [0,1].toFinset = ({0,1} : Finset ℕ) := rfl
    rw [← h]
    exact (List.toFinset_sort (r := (· ≤ ·)) (by decide)).mpr (by decide)
  rw [hsort]
  decide

private lemma fib_four_s3_1_3 : stage_arc_dispersion 3 (1 : ZMod 3) 3 = 0 := by
  unfold stage_arc_dispersion circular_arc_lengths
  rw [show Finset.range 3 = ({0,1,2} : Finset ℕ) by decide]
  rw [show ({0,1,2} : Finset ℕ) = insert 0 (insert 1 (insert 2 ∅)) from rfl]
  rw [Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_empty]
  rw [show ((↑(0:ℕ) : ZMod 3) * 1).val = 0 by
       rw [show ((0:ℕ) : ZMod 3) * 1 = ((1*0 : ℕ) : ZMod 3) by push_cast; ring, ZMod.val_natCast]]
  rw [show ((↑(1:ℕ) : ZMod 3) * 1).val = 1 by
       rw [show ((1:ℕ) : ZMod 3) * 1 = ((1*1 : ℕ) : ZMod 3) by push_cast; ring, ZMod.val_natCast]]
  rw [show ((↑(2:ℕ) : ZMod 3) * 1).val = 2 by
       rw [show ((2:ℕ) : ZMod 3) * 1 = ((1*2 : ℕ) : ZMod 3) by push_cast; ring, ZMod.val_natCast]]
  dsimp only
  rw [show (insert (0:ℕ) (insert 1 (insert 2 ∅))) = ({0,1,2} : Finset ℕ) from rfl]
  have hsort : ({0,1,2} : Finset ℕ).sort (· ≤ ·) = [0,1,2] := by
    have h : [0,1,2].toFinset = ({0,1,2} : Finset ℕ) := rfl
    rw [← h]
    exact (List.toFinset_sort (r := (· ≤ ·)) (by decide)).mpr (by decide)
  rw [hsort]
  decide

private lemma fib_four_c3_2 : cumulative_arc_dispersion 3 (2 : ZMod 3) = 4 := by
  unfold cumulative_arc_dispersion
  rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2 + 1)]
  rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 1 + 1)]
  rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 0 + 1)]
  rw [fib_four_s3_2_1, fib_four_s3_2_2, fib_four_s3_2_3]
  norm_num

private lemma fib_four_c3_1 : cumulative_arc_dispersion 3 (1 : ZMod 3) = 4 := by
  unfold cumulative_arc_dispersion
  rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2 + 1)]
  rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 1 + 1)]
  rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 0 + 1)]
  rw [fib_four_s3_1_1, fib_four_s3_1_2, fib_four_s3_1_3]
  norm_num

private lemma fib_four_c3_unit (r : (ZMod 3)ˣ) : cumulative_arc_dispersion 3 (r : ZMod 3) = 4 := by
  have hval0 : (r : ZMod 3).val ≠ 0 := (ZMod.val_ne_zero _).mpr (Units.ne_zero r)
  have hvalt : (r : ZMod 3).val < 3 := ZMod.val_lt _
  have hcast : (((r : ZMod 3).val : ℕ) : ZMod 3) = (r : ZMod 3) := ZMod.natCast_zmod_val _
  rcases (by omega : (r : ZMod 3).val = 1 ∨ (r : ZMod 3).val = 2) with h | h
  · rw [← hcast, h]; exact fib_four_c3_1
  · rw [← hcast, h]; exact fib_four_c3_2

private lemma fib_four_min'_eq_of_forall_eq {s : Finset ℕ} {a : ℕ} (h : ∀ x ∈ s, x = a) (hne : s.Nonempty) :
    s.min' hne = a := by
  obtain ⟨x, hx⟩ := hne
  have hmem : a ∈ s := h x hx ▸ hx
  exact le_antisymm (Finset.min'_le _ _ hmem) (Finset.le_min' _ _ a (fun y hy => (h y hy).ge))

private lemma fib_four_min3 : min_cumulative_arc_dispersion 3 = 4 := by
  unfold min_cumulative_arc_dispersion
  rw [dif_pos (by norm_num : 2 ≤ 3)]
  exact fib_four_min'_eq_of_forall_eq (fun x hx => by
    rw [Finset.mem_image] at hx
    obtain ⟨r, -, hr⟩ := hx
    rw [← hr]; exact fib_four_c3_unit r) _

/-- Case n = 4 of OP-2708: m(F_4) = Phi(F_4, F_3). -/
theorem fibonacci_cumulative_arc_dispersion_four :
    min_cumulative_arc_dispersion (Nat.fib 4) =
      cumulative_arc_dispersion (Nat.fib 4) (Nat.fib 3) := by
  show min_cumulative_arc_dispersion 3 = cumulative_arc_dispersion 3 (2 : ZMod 3)
  rw [fib_four_min3, fib_four_c3_2]
