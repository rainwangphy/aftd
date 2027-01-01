import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairShiftedInventory
import AFTD.Kb.GameTheoryEconomics.UnitRankColorPairs

/-!
# rank_pair_anchored_transfer

Topic: social_choice   Node: dcaa3764d7ff

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. For the binary X-ray problem see https://math.mit.edu/~apost/papers/xray.pdf#page=9 and arXiv:2608.01442 Theorem 1.7 (fractional realization). Endpoint version of the transfer. See also rank_pair_anchored_three_obstruction for sharpness.

Let A and B be permutations of the ranks zero through n−1. If A(y) is zero and B(x) is n−1, one may decrease the sum at x and increase that at y by any t from zero to two, leaving all other sums unchanged, and still obtain a sum of two rank permutations.
-/

namespace RankPairSlides
open Finset

private lemma slide_sum (n : ℕ) (A B : Equiv.Perm (Fin n)) (x y : Fin n)
    (hi : (B x).val+1 = n) (lo : (A y).val = 0) (k : ℕ) (f : ℕ → ℤ) :
    (∑ i, f (if i = y then k else (A i).val-1)) +
      (∑ i, f (if i = x then n-1 else (B i).val+1+k)) =
    (∑ r : Fin n, f r.val) + ∑ r : Fin n, f (r.val+k) := by
  let p (r : ℕ) := f (if r = 0 then k else r-1)
  let q (r : ℕ) := f (if r = n-1 then n-1 else r+1+k)
  have a (i : Fin n) : f (if i = y then k else (A i).val-1) = p (A i).val := by
    have : (A i).val = 0 ↔ i = y := by rw [← lo,Fin.val_inj,A.injective.eq_iff]
    simp only [p,this]
  have b (i : Fin n) : f (if i = x then n-1 else (B i).val+1+k) = q (B i).val := by
    have : (B i).val = n-1 ↔ i = x := by
      rw [show n-1 = (B x).val by omega,Fin.val_inj,B.injective.eq_iff]
    simp only [q,this]
  simp only [a,b]
  rw [Equiv.sum_comp A (fun r => p r.val),Equiv.sum_comp B (fun r => q r.val)]
  cases n with
  | zero => simp
  | succ m =>
    have ep : ∑ r : Fin (m+1), p r.val = f k + ∑ r : Fin m, f r.val := by
      rw [Fin.sum_univ_succ]; simp [p]
    have eq : ∑ r : Fin (m+1), q r.val = (∑ r : Fin m, f (r.val+1+k)) + f m := by
      rw [Fin.sum_univ_castSucc]
      have small (r : Fin m) : r.val ≠ m := r.isLt.ne
      simp [q,small]
    rw [ep,eq,Fin.sum_univ_castSucc (fun r : Fin (m+1) => f r.val),
      Fin.sum_univ_succ (fun r : Fin (m+1) => f (r.val+k))]
    simp only [Fin.val_last,Fin.val_castSucc,Fin.val_succ,Fin.val_zero,zero_add]
    ring

end RankPairSlides
open RankPairSlides Finset

theorem rank_pair_anchored_transfer (n : ℕ) (A B : Equiv.Perm (Fin n)) (x y : Fin n)
    (hi : (B x).val+1 = n) (lo : (A y).val = 0) (t : ℕ) (bound : t ≤ 2) :
    ∃ C D : Equiv.Perm (Fin n), ∀ i,
      (C i).val + (D i).val + (if i = x then t else 0) =
      (A i).val + (B i).val + (if i = y then t else 0) := by
  rcases Nat.eq_zero_or_pos t with rfl|ht
  · exact ⟨A,B,by simp⟩
  let k := t-1
  let T (i) : Fin 2 → ℕ :=
    ![if i = y then k else (A i).val-1, if i = x then n-1 else (B i).val+1+k]
  have pool (f : ℕ → ℤ) : (∑ i, ∑ a, f (T i a)) =
      (∑ r : Fin n, f r.val) + ∑ r : Fin n, f (r.val+k) := by
    simp only [Fin.sum_univ_two,sum_add_distrib]
    exact slide_sum n A B x y hi lo k f
  have sol : ∃ C D : Equiv.Perm (Fin n), ∀ i,
      (C i).val + (D i).val + k = T i 0 + T i 1 := by
    rcases show k = 0 ∨ k = 1 by omega with e|e
    · have p (f : ℕ → ℤ) : (∑ i, ∑ a, f (T i a)) = 2 * ∑ r : Fin n, f r.val := by
        rw [pool,e]
        simp [two_mul]
      obtain ⟨C,P,h⟩ := unit_rank_color_pairs n T p
      refine ⟨P 0,P 1,fun i => ?_⟩
      have b := Equiv.sum_comp (C i) (T i)
      rw [Fin.sum_univ_two,Fin.sum_univ_two,h,h] at b
      simpa only [e,add_zero] using b
    · rw [e]
      apply rank_pair_shifted_inventory
      simpa only [e] using pool
  obtain ⟨C,D,hh⟩ := sol
  refine ⟨C,D,fun i => ?_⟩
  have e := hh i
  change (C i).val + (D i).val + k =
      (if i = y then k else (A i).val-1) + (if i = x then n-1 else (B i).val+1+k) at e
  have p : i = y ↔ (A i).val = 0 := by rw [← lo,Fin.val_inj,A.injective.eq_iff]
  have q : i = x ↔ (B i).val = n-1 := by
    rw [show n-1 = (B x).val by omega,Fin.val_inj,B.injective.eq_iff]
  split_ifs at e ⊢ <;> omega
