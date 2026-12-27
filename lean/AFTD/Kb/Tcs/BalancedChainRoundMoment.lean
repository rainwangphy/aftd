import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainFloat

/-!
# balanced_chain_round_moment

Topic: combinatorics   Node: de748809158c

Provenance: helper lemma. OP-4444, arXiv:2612.39219 §§2, 6 and 7. Helper for balanced_chain_projection_product and the size question balanced_chain_quadratic.

For every real matrix with b rows and p columns and all entries of absolute value at most one, some choice of signs on its columns makes the sum of the fourth powers of the signed row sums at most 64 times b times the square of the smaller of b and p.
-/

open Finset
namespace ChainRound

private def pot (s n : ℝ) := s^4 + 32*n*s^2 + 64*n^2

private lemma step (s d n : ℝ) (hd : |d| ≤ 2) (hn : 0 ≤ n) :
    pot (s+d) n ≤ pot s (n+1) + (4*s^3+64*n*s)*d := by
  have e : 0 ≤ 4 - d^2 := by nlinarith [(abs_le.mp hd).1, (abs_le.mp hd).2]
  unfold pot
  nlinarith only [sq_nonneg ((s-d)*d), mul_nonneg (sq_nonneg s) e,
    mul_nonneg (sq_nonneg d) e, mul_nonneg hn e, e]

set_option maxHeartbeats 1300000 in
private lemma round {p b : ℕ} (v : Fin b → Fin p → ℝ) (hv : ∀ j i, |v j i| ≤ 1)
    (S : Finset (Fin p)) (x : Fin p → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (sat : ∀ i, i ∉ S → |x i| = 1) :
    ∃ y : Fin p → ℝ, (∀ i, |y i| = 1) ∧
      ∑ j, (∑ i, v j i * y i)^4 ≤ ∑ j, pot (∑ i, v j i * x i) S.card := by
  induction S using Finset.induction_on generalizing x with
  | empty => exact ⟨x,fun i => sat i (notMem_empty _), by simp [pot]⟩
  | @insert i S hi ih =>
    let s (j : Fin b) := ∑ k, v j k * x k
    let G := ∑ j, (4*(s j)^3 + 64*(S.card : ℝ)*s j)*v j i
    have choose : ∃ z : ℝ, |z| = 1 ∧ G*(z-x i) ≤ 0 := by
      rcases le_total G 0 with h|h
      · exact ⟨1,abs_one,mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr (abs_le.mp (hx i)).2)⟩
      · exact ⟨-1,by norm_num,mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr (abs_le.mp (hx i)).1)⟩
    obtain ⟨z,hz,hG⟩ := choose
    let y := Function.update x i z
    have hy (k) : |y k| ≤ 1 := by
      by_cases e : k = i
      · simpa [y,e] using hz.le
      · simpa [y,e] using hx k
    have sa (k) (hk : k ∉ S) : |y k| = 1 := by
      by_cases e : k = i
      · simpa [y,e] using hz
      · simpa [y,e] using sat k (by simp [hk,e])
    obtain ⟨w,hw,bnd⟩ := ih y hy sa
    refine ⟨w,hw,bnd.trans ?_⟩
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have each (j : Fin b) : pot (∑ k, v j k * y k) S.card ≤
        pot (s j) (S.card+1) + (4*(s j)^3+64*(S.card : ℝ)*s j)*v j i*(z-x i) := by
      have ey : ∑ k, v j k * y k = s j + v j i * (z-x i) := by
        unfold s
        rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun k => v j k * x k) (mem_univ i)]
        have eq : ∑ k ∈ univ.erase i, v j k * y k = ∑ k ∈ univ.erase i, v j k * x k := by
          exact sum_congr rfl fun k hk => by simp [y,(mem_erase.mp hk).1]
        rw [eq,show y i = z by simp [y]]
        ring
      have ed : |v j i * (z-x i)| ≤ 2 := by
        rw [abs_mul]
        calc
          _ ≤ 1 * (|z| + |x i|) := mul_le_mul (hv j i) (abs_sub _ _) (abs_nonneg _) zero_le_one
          _ ≤ _ := by rw [hz]; linarith [hx i]
      rw [ey,mul_assoc _ (v j i)]
      exact step _ _ _ ed (by positivity)
    have all := sum_le_sum (s := univ) (fun j _ => each j)
    rw [sum_add_distrib,← sum_mul] at all
    exact all.trans (add_le_of_nonpos_right hG)

end ChainRound

open Finset
set_option maxHeartbeats 1300000 in

theorem balanced_chain_round_moment {p b : ℕ} (v : Fin b → Fin p → ℝ) (hv : ∀ j i, |v j i| ≤ 1) :
    ∃ y : Fin p → ℝ, (∀ i, |y i| = 1) ∧
      ∑ j, (∑ i, v j i * y i)^4 ≤ 64 * (b : ℝ) * (min b p : ℕ)^2 := by
  obtain ⟨x,hx,hz,hm⟩ := balanced_chain_float v
  let S := univ.filter fun i => |x i| < 1
  have hS : S.card ≤ min b p := le_min hm (by simpa using card_le_univ S)
  obtain ⟨y,hy,h⟩ := ChainRound.round v hv S x hx (fun i hi =>
    le_antisymm (hx i) (le_of_not_gt (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))))
  refine ⟨y,hy,h.trans ?_⟩
  simp [ChainRound.pot,hz]
  rw [← mul_assoc,mul_comm (b : ℝ)]
  gcongr
  exact_mod_cast hS
