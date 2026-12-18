import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiTerminalProjectionIdentity
import AFTD.Kb.Tcs.BonsaiPruningColumnCongruence
import AFTD.Kb.Tcs.BonsaiSignedTerminalProduct
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiPruningColumn
import AFTD.Kb.Tcs.BonsaiHookExcessBound
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.BonsaiTerminalProduct
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_hooks_terminal_residue

Topic: combinatorics   Node: fee68c1d38ee

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. General constraint on terminal paths from the hook moments. Experiments 66051, 66064, 66087.

Suppose two rooted ancestor orders have the same number of vertices and leaves, and both satisfy the excess bound e through deficit k<n. When 2j+e≤k, agreement of the hook moments through deficit 2j+e forces n−j to divide M times the difference at coefficient j of the signed terminal products for any M divisible by 1 through j+e.
-/

namespace BonsaiSigned
open Polynomial Finset
open scoped Classical
noncomputable section
variable {n k e j M : ℕ} {A B : Fin n → Fin n → Prop}
private abbrev P := Polynomial ℤ

private theorem endpoint (hA : is_bonsai_ancestor_order A) (hk : k < n)
    (ha : bonsai_hook_excess_bound A k e) (hj : 2*j+e ≤ k) :
    (bonsai_signed_terminal_product A k e).coeff j =
      if j+bonsai_fringe_count A 1+e ≤ n then
        (-1:ℤ)^j * (bonsai_pruning_column A k e j).eval₂ (Nat.castRingHom ℤ) (-1)
      else 0 := by
  let I : Ideal P := Ideal.span {(X:P)^(j+1)}
  let f := Ideal.Quotient.mk I
  have h0 : (f X)^(j+1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let Y := (range (j+1)).filter fun i => i+bonsai_fringe_count A 1+e ≤ n
  let b (i : ℕ) := (-1:ℤ)^i * (bonsai_pruning_column A k e i).eval₂
    (Nat.castRingHom ℤ) (-1)
  let Q : P := ∑ i ∈ Y, C (b i) * X^i
  have m (v : ℤ) : f (C v) = (v : P ⧸ I) := by
    rw [show (C v : P) = (v:P) by simpa only [Int.cast_id] using C_eq_intCast (R:=ℤ) v,map_intCast]
  have mp (T : Polynomial ℕ) :
      ((T.eval₂ (Nat.castRingHom ℤ) (-1):ℤ) : P ⧸ I) =
        T.eval₂ (Nat.castRingHom (P ⧸ I)) (-1) := by
    simp [eval₂_eq_sum,Polynomial.sum]
  have left : f Q =
      ∑ i ∈ Y, (-(f X))^i *
        (bonsai_pruning_column A k e i).eval₂ (Nat.castRingHom (P ⧸ I)) (-1) := by
    unfold Q
    rw [map_sum]
    refine sum_congr rfl ?_
    intro i _
    unfold b
    rw [map_mul,m,map_pow,Int.cast_mul,mp,Int.cast_pow,Int.cast_neg,Int.cast_one,
      neg_eq_neg_one_mul (f X),mul_pow]
    ring
  have r := bonsai_terminal_projection_identity hA hk ha hj (P ⧸ I) (f X) h0
  have eq : f Q = f (bonsai_signed_terminal_product A k e) := by
    rw [left]
    refine r.trans ?_
    simp only [bonsai_signed_terminal_product,bonsai_terminal_product,map_sum,map_mul,map_neg,
      map_one,map_pow,map_prod]
  have dv : (X:P)^(j+1) ∣ Q - bonsai_signed_terminal_product A k e := by
    have g : f (Q - bonsai_signed_terminal_product A k e) = 0 := by rw [map_sub,eq,sub_self]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp g)
  have z := X_pow_dvd_iff.mp dv j (Nat.lt_succ_self j)
  rw [coeff_sub,sub_eq_zero] at z
  rw [← z]
  unfold Q
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  simp [Y,b]

private theorem result {n k e j M : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hk : k < n) (hj : 2*j+e ≤ k)
    (ha : bonsai_hook_excess_bound A k e) (hb : bonsai_hook_excess_bound B k e)
    (hl : bonsai_fringe_count A 1 = bonsai_fringe_count B 1)
    (hm : ∀ i : ℕ, i ≤ 2*j+e → bonsai_hook_moment A (n-i) = bonsai_hook_moment B (n-i))
    (hd : ∀ i : ℕ, 0 < i → i ≤ j+e → i ∣ M) :
    ((n-j:ℕ):ℤ) ∣ (M:ℤ) * ((bonsai_signed_terminal_product A k e).coeff j -
      (bonsai_signed_terminal_product B k e).coeff j) := by
  rw [endpoint hA hk ha hj,endpoint hB hk hb hj,hl]
  split
  · rw [← mul_sub,mul_left_comm]
    exact dvd_mul_of_dvd_right
      ((bonsai_pruning_column_congruence hA hB hk hj ha hb hl hm hd).2 (-1)) _
  · simp
end
end BonsaiSigned

theorem bonsai_hooks_terminal_residue {n k e j M : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hk : k < n) (hj : 2*j+e ≤ k)
    (ha : bonsai_hook_excess_bound A k e) (hb : bonsai_hook_excess_bound B k e)
    (hl : bonsai_fringe_count A 1 = bonsai_fringe_count B 1)
    (hm : ∀ i : ℕ, i ≤ 2*j+e → bonsai_hook_moment A (n-i) = bonsai_hook_moment B (n-i))
    (hd : ∀ i : ℕ, 0 < i → i ≤ j+e → i ∣ M) :
    ((n-j:ℕ):ℤ) ∣ (M:ℤ) * ((bonsai_signed_terminal_product A k e).coeff j -
      (bonsai_signed_terminal_product B k e).coeff j) := by
  exact BonsaiSigned.result hA hB hk hj ha hb hl hm hd
