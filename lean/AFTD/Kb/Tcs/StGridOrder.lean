import AFTD.Prelude

/-!
# st_grid_order

Topic: graphs   Node: e313591a9a17

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. See also the endpoint technique in state/techniques/2026-12-29-op-4398-5.md. Experiments 103308.

For any arrangement of nine distinct natural numbers in a three by three array there are two distinct rows and two distinct columns whose two diagonal pairs do not cross in the linear order. Pairs cross if exactly one endpoint of one pair lies strictly between the endpoints of the other.
-/

namespace STGrid

def Between (a b z : ℕ) : Prop := min a b < z ∧ z < max a b

def Cross (a b c d : ℕ) : Prop :=
  (Between a b c ∧ ¬ Between a b d) ∨ (Between a b d ∧ ¬ Between a b c)

private def up (a b : ℕ) : ℕ := if a < b then 1 else 0

-- Orient both horizontal sides to the right and both vertical sides downwards.
-- Crossing diagonals force an odd number of increasing sides.
set_option maxHeartbeats 1000000 in
private lemma rectangle {a b c d : ℕ} (h : Cross a b c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    (up a c + up d b + up a d + up c b) % 2 = 1 := by
  unfold Cross Between at h
  unfold up
  split_ifs <;> first | decide | (exfalso; omega)

-- Summing the three rectangles between two rows counts every vertical side twice.
private lemma cancel_sides {a b c d e f x y z : ℕ}
    (h₁ : (a+d+x+y) % 2 = 1) (h₂ : (b+e+y+z) % 2 = 1)
    (h₃ : (c+f+z+x) % 2 = 1) :
    ((a+b+c) + (d+e+f)) % 2 = 1 := by
  omega

private lemma impossible {a b c : ℕ} (h₁ : (a+b) % 2 = 1)
    (h₂ : (b+c) % 2 = 1) (h₃ : (c+a) % 2 = 1) : False := by
  omega

end STGrid

theorem st_grid_order (f : Fin 3 → Fin 3 → ℕ)
    (inj : ∀ i j k l, f i j = f k l → i = k ∧ j = l) :
    ∃ i j k l, i ≠ j ∧ k ≠ l ∧ ¬ STGrid.Cross (f i k) (f j l) (f i l) (f j k) := by
  by_contra hn
  have odd (i j k l : Fin 3) (ij : i ≠ j) (kl : k ≠ l) :
      (STGrid.up (f i k) (f i l) + STGrid.up (f j k) (f j l) +
       STGrid.up (f i k) (f j k) + STGrid.up (f i l) (f j l)) % 2 = 1 := by
    have h : STGrid.Cross (f i k) (f j l) (f i l) (f j k) := by
      by_contra hnc
      exact hn ⟨i, j, k, l, ij, kl, hnc⟩
    exact STGrid.rectangle h
      (fun e => kl (inj i k i l e).2)
      (fun e => ij (inj i k j k e).1)
      (fun e => ij (inj j l i l e).1.symm)
      (fun e => kl (inj j l j k e).2.symm)
  let total (i : Fin 3) :=
    STGrid.up (f i 0) (f i 1) + STGrid.up (f i 1) (f i 2) + STGrid.up (f i 2) (f i 0)
  have opposite (i j : Fin 3) (ij : i ≠ j) : (total i + total j) % 2 = 1 :=
    STGrid.cancel_sides (odd i j 0 1 ij (by decide)) (odd i j 1 2 ij (by decide))
      (odd i j 2 0 ij (by decide))
  exact STGrid.impossible (opposite 0 1 (by decide)) (opposite 1 2 (by decide))
    (opposite 2 0 (by decide))
