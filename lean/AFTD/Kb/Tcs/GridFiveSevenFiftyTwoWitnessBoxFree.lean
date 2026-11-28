import AFTD.Prelude
import AFTD.Kb.Tcs.GridBoxFree
import AFTD.Kb.Tcs.GridFiveSevenFiftyTwoLayerMasks

/-!
# grid_five_seven_fifty_two_witness_box_free

Topic: combinatorics   Node: bc430f20c356

Provenance: original. Related work: arXiv:2611.19635, sections 5 and 6. OP-1867. Experiments 44354 and 44355 construct and independently check the order-three orbit packing.

The explicit binary coloring with the specified 35 masks contains no monochromatic axis-parallel box anywhere in the five-by-seven-by-fifty-two grid.
-/

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

private def grid57ColorBits (n w : ℕ) (b : Bool) : ℕ :=
  if b then w else w ^^^ (2^n - 1)

private def grid57SlotBits (n : ℕ) (w : Fin 5 → Fin 7 → ℕ) (x u : Fin 5) (j k : Fin 7) (b : Bool) : ℕ :=
  grid57ColorBits n (w x j) b &&& grid57ColorBits n (w x k) b &&&
  grid57ColorBits n (w u j) b &&& grid57ColorBits n (w u k) b

private theorem grid57CertSound {n : ℕ} (w : Fin 5 → Fin 7 → ℕ)
    (hc : ∀ x u : Fin 5, ∀ j k : Fin 7, ∀ b : Bool, x < u → j < k →
      let m := grid57SlotBits n w x u j k b
      m = 0 ∨ m = 2 ^ m.log2) :
    grid_box_free (fun x j (z : Fin n) => (w x j).testBit z.val) := by
  intro x u j k z v hx hj hz hv
  obtain ⟨h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hv
  let b := (w x j).testBit z.val
  have selected (a : ℕ) (l : Fin n) (color : Bool) (ha : a.testBit l.val = color) :
      (grid57ColorBits n a color).testBit l.val = true := by
    cases color <;> simp [grid57ColorBits, ha, l.isLt]
  have hit (l : Fin n) (ha : (w x j).testBit l.val = b) (hb : (w x k).testBit l.val = b)
      (hd : (w u j).testBit l.val = b) (he : (w u k).testBit l.val = b) :
      (grid57SlotBits n w x u j k b).testBit l.val = true := by
    simp only [grid57SlotBits, Nat.testBit_and, selected _ l b ha, selected _ l b hb,
      selected _ l b hd, selected _ l b he, Bool.and_self]
  have h₁ := hit z rfl h₂.symm h₃.symm h₄.symm
  have h₂' := hit v h₅.symm h₆.symm h₇.symm h₈.symm
  rcases hc x u j k b hx hj with h | h
  · rw [h] at h₁
    simp at h₁
  · rw [h, Nat.testBit_two_pow, decide_eq_true_eq] at h₁ h₂'
    exact (Nat.ne_of_lt hz) (h₁.symm.trans h₂')

theorem grid_five_seven_fifty_two_witness_box_free : grid_box_free (fun (x : Fin 5) (j : Fin 7) (z : Fin 52) => (grid_five_seven_fifty_two_layer_masks x j).testBit z.val) := by
  apply grid57CertSound
  decide
