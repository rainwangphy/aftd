import AFTD.Prelude
import AFTD.Kb.Tcs.QracCliffordGenerator
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# qrac_clifford_generator_mul_self

Topic: quantum   Node: fc6b142205dd

Provenance: helper lemma. Sanity lemma for qrac_clifford_generator; arXiv:2612.05055 Eq. (14).

For every n and i : Fin n, the matrix qrac_clifford_generator n i squares to the identity matrix.
-/

namespace QracCanon
open Finset

theorem cnt_flip_ge {n : ℕ} (x : Fin n → Bool) (i j : Fin n) (hij : i ≤ j) :
    (univ.filter (fun k : Fin n => k < i ∧ Function.update x j (!(x j)) k = true)) =
      univ.filter (fun k : Fin n => k < i ∧ x k = true) := by
  apply filter_congr
  intro k _
  have hk : k < i → k ≠ j := fun h => ne_of_lt (lt_of_lt_of_le h hij)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rwa [Function.update_of_ne (hk h1)] at h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rwa [Function.update_of_ne (hk h1)]⟩

noncomputable def sgn {n : ℕ} (i : Fin n) (x : Fin n → Bool) : ℂ :=
  if Even (univ.filter (fun k : Fin n => k < i ∧ x k = true)).card then (1:ℂ) else -1

theorem sgn_sq {n : ℕ} (i : Fin n) (x : Fin n → Bool) : sgn i x * sgn i x = 1 := by
  unfold sgn; split_ifs <;> norm_num

theorem sgn_flip_ge {n : ℕ} (x : Fin n → Bool) (i j : Fin n) (hij : i ≤ j) :
    sgn i (Function.update x j (!(x j))) = sgn i x := by
  unfold sgn; rw [cnt_flip_ge x i j hij]

theorem sgn_flip_lt {n : ℕ} (x : Fin n → Bool) (i j : Fin n) (hij : i < j) :
    sgn j (Function.update x i (!(x i))) = - sgn j x := by
  have key : (univ.filter (fun k : Fin n => k < j ∧ Function.update x i (!(x i)) k = true)).card + 1 =
        (univ.filter (fun k : Fin n => k < j ∧ x k = true)).card ∨
      (univ.filter (fun k : Fin n => k < j ∧ Function.update x i (!(x i)) k = true)).card =
        (univ.filter (fun k : Fin n => k < j ∧ x k = true)).card + 1 := by
    by_cases hx' : x i = true
    · left
      have hx := hx'
      have : univ.filter (fun k : Fin n => k < j ∧ Function.update x i (!(x i)) k = true) =
          (univ.filter (fun k : Fin n => k < j ∧ x k = true)).erase i := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_erase]
        by_cases hk : k = i
        · subst hk; simp [hx]
        · simp [hk]
      rw [this, card_erase_of_mem (by simp [hx, hij])]
      have : 0 < (univ.filter (fun k : Fin n => k < j ∧ x k = true)).card :=
        card_pos.mpr ⟨i, by simp [hx, hij]⟩
      omega
    · right
      have hx : x i = false := by simpa using hx'
      have : univ.filter (fun k : Fin n => k < j ∧ Function.update x i (!(x i)) k = true) =
          insert i (univ.filter (fun k : Fin n => k < j ∧ x k = true)) := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        by_cases hk : k = i
        · subst hk; simp [hx, hij]
        · simp [hk]
      rw [this, card_insert_of_notMem (by simp [hx])]
  unfold sgn
  rcases key with h | h
  · rw [← h]
    by_cases he : Even (univ.filter (fun k : Fin n => k < j ∧ Function.update x i (!(x i)) k = true)).card
    · rw [if_pos he, if_neg (by rw [Nat.even_add_one]; exact not_not.mpr he)]; norm_num
    · rw [if_neg he, if_pos (by rw [Nat.even_add_one]; exact he)]
  · rw [h]
    by_cases he : Even (univ.filter (fun k : Fin n => k < j ∧ x k = true)).card
    · rw [if_pos he, if_neg (by rw [Nat.even_add_one]; exact not_not.mpr he)]
    · rw [if_neg he, if_pos (by rw [Nat.even_add_one]; exact he)]; norm_num

theorem gen_apply {n : ℕ} (i : Fin n) (y x : Fin n → Bool) :
    qrac_clifford_generator n i y x = if y = Function.update x i (!(x i)) then sgn i x else 0 := rfl

theorem mul_apply' {n : ℕ} (i j : Fin n) (y x : Fin n → Bool) :
    (qrac_clifford_generator n i * qrac_clifford_generator n j) y x =
      if y = Function.update (Function.update x j (!(x j))) i (!(Function.update x j (!(x j)) i))
      then sgn i (Function.update x j (!(x j))) * sgn j x else 0 := by
  rw [Matrix.mul_apply, sum_eq_single (Function.update x j (!(x j)))]
  · rw [gen_apply, gen_apply, if_pos rfl]
    split_ifs <;> simp
  · intro z _ hz
    rw [gen_apply i y z, gen_apply j z x, if_neg hz, mul_zero]
  · intro h; exact absurd (mem_univ _) h

end QracCanon

theorem qrac_clifford_generator_mul_self (n : ℕ) (i : Fin n) :
    qrac_clifford_generator n i * qrac_clifford_generator n i = 1 := by
  ext y x
  rw [QracCanon.mul_apply', QracCanon.sgn_flip_ge x i i le_rfl, QracCanon.sgn_sq, Matrix.one_apply]
  have h : Function.update (Function.update x i (!(x i))) i (!(Function.update x i (!(x i)) i)) = x := by
    simp
  rw [h]
