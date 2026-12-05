import AFTD.Prelude
import AFTD.Kb.Tcs.HittingSplicePathPairGain

/-!
# hitting_splice_path_pair_switch_point

Topic: graphs   Node: 7eb03df6f5d7

Provenance: helper lemma. Finite line-coordinate reduction for the rooted pendant-path splice question OP-2995. The graph index is motivated by arXiv:2611.34295, Section 3. Experiment 51874.

On ordered path positions i≤j with the old attachment at or before the midpoint, the change of absolute pair offsets minus its signed edge-crossing term is between zero and the positive-part contribution on the diagonals i+j<t. The upper bound is exact when the attachment is at the midpoint.
-/

open Finset
namespace SpliceLine

theorem rising (m t a i j : ℕ) (hij : i ≤ j) :
    (coord m t 0 j-coord m t 0 i) - (coord m t a j-coord m t a i) =
      2*(m:ℚ)*((min j a : ℕ) - (min i a : ℕ) : ℚ) := by
  simp only [coord, Nat.cast_zero, sub_zero, zero_mul, add_zero, abs_of_nonneg (Nat.cast_nonneg i : 0 ≤ (i:ℚ)), abs_of_nonneg (Nat.cast_nonneg j : 0 ≤ (j:ℚ))]
  rcases le_total j a with hj | hj
  · have hi := hij.trans hj
    rw [min_eq_left hj,min_eq_left hi,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hj) : (j:ℚ)-a ≤ 0),
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hi) : (i:ℚ)-a ≤ 0)]
    ring
  · rw [min_eq_right hj,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hj))]
    rcases le_total i a with hi | hi
    · rw [min_eq_left hi,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hi))]; ring
    · rw [min_eq_right hi,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hi))]; ring

theorem diff (m t a i j : ℕ) :
    coord m t a j-coord m t a i = ((j:ℚ)-i)*((i:ℚ)+j-t) +
      (m:ℚ)*(|(j:ℚ)-a|-|(i:ℚ)-a|) := by unfold coord; ring

theorem newDiff (m t i j : ℕ) :
    coord m t 0 j-coord m t 0 i = ((j:ℚ)-i)*((i:ℚ)+j-t+m) := by
  rw [diff]
  simp only [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg i : 0 ≤ (i:ℚ)), abs_of_nonneg (Nat.cast_nonneg j : 0 ≤ (j:ℚ))]
  ring

theorem abs_order (i j a : ℕ) (hij : i ≤ j) (hs : 2*a ≤ i+j) :
    |(i:ℚ)-a| ≤ |(j:ℚ)-a| := by
  have hj : a ≤ j := by omega
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hj) : 0 ≤ (j:ℚ)-a), abs_le]
  constructor <;> linarith only [show (i:ℚ) ≤ j by exact_mod_cast hij,
    show 2*(a:ℚ) ≤ i+j by exact_mod_cast hs]

theorem abs_rev (i j a : ℕ) (hij : i ≤ j) (hs : i+j ≤ 2*a) :
    |(j:ℚ)-a| ≤ |(i:ℚ)-a| := by
  have hi : i ≤ a := by omega
  rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hi) : (i:ℚ)-a ≤ 0), abs_le]
  constructor <;> linarith only [show (i:ℚ) ≤ j by exact_mod_cast hij,
    show (i:ℚ)+j ≤ 2*a by exact_mod_cast hs]

def switchCap (m t i j : ℕ) : ℚ :=
  if i+j < t then 2 * max (coord m t 0 j-coord m t 0 i) 0 else 0

end SpliceLine
open SpliceLine

theorem hitting_splice_path_pair_switch_point (m t a i j : ℕ) (ha : 2*a ≤ t) (hij : i ≤ j) :
    let u := coord m t 0 j-coord m t 0 i
    let v := coord m t a j-coord m t a i
    let e := |u|-|v|-2*(m:ℚ)*signedStep t a i j
    0 ≤ e ∧ e ≤ switchCap m t i j ∧ (2*a=t → e = switchCap m t i j) := by
  dsimp only
  let u := coord m t 0 j-coord m t 0 i
  let v := coord m t a j-coord m t a i
  have hdiff : u-v = 2*(m:ℚ)*((min j a : ℕ) - (min i a : ℕ) : ℚ) := rising _ _ _ _ _ hij
  have hd : v ≤ u := by
    have h : (0:ℚ) ≤ (min j a : ℕ) - (min i a : ℕ) := sub_nonneg.mpr
      (by exact_mod_cast min_le_min_right a hij)
    linarith only [hdiff, mul_nonneg (by positivity : 0 ≤ 2*(m:ℚ)) h]
  change 0 ≤ |u|-|v|-_ ∧ |u|-|v|-_ ≤ _ ∧ (2*a=t → |u|-|v|-_ = _)
  by_cases hs : t ≤ i+j
  · have hv : 0 ≤ v := by
      rw [show v = _ from diff m t a i j]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hij))
        (sub_nonneg.mpr (by exact_mod_cast hs))) (mul_nonneg (Nat.cast_nonneg _)
          (sub_nonneg.mpr (abs_order i j a hij (ha.trans hs))))
    have hu := hv.trans hd
    simp only [signedStep,if_pos hs,one_mul,switchCap,if_neg (not_lt.mpr hs),abs_of_nonneg hv,abs_of_nonneg hu,← hdiff,sub_self]
    simp
  · have hlt := lt_of_not_ge hs
    have hcap : switchCap m t i j = 2*max u 0 := if_pos hlt
    have he : |u|-|v|-2*(m:ℚ)*signedStep t a i j = 2*(max u 0 - max v 0) := by
      simp only [signedStep,if_neg hs,neg_one_mul,mul_neg,← hdiff]
      cases le_total u 0 with
      | inl h => rw [abs_of_nonpos h,abs_of_nonpos (hd.trans h),max_eq_right h,max_eq_right (hd.trans h)]; ring
      | inr h =>
        rw [abs_of_nonneg h,max_eq_left h]
        rcases le_total v 0 with h' | h'
        · rw [abs_of_nonpos h',max_eq_right h']; ring
        · rw [abs_of_nonneg h',max_eq_left h']; ring
    rw [he,hcap]
    refine ⟨by linarith only [max_le_max_right 0 hd],by linarith only [le_max_right v (0:ℚ)],?_⟩
    intro hb
    have hv : v ≤ 0 := by
      rw [show v = _ from diff m t a i j]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast hij))
        (sub_nonpos.mpr (by exact_mod_cast hlt.le))) (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
          (sub_nonpos.mpr (abs_rev i j a hij (hb ▸ hlt.le))))
    rw [max_eq_right hv,sub_zero]
