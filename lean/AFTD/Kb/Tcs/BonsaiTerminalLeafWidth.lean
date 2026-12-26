import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiTerminalDirectionCenters
import AFTD.Kb.Tcs.BonsaiTerminalCenterWidth
import AFTD.Kb.Tcs.BonsaiTerminalRankOneIdeals
import AFTD.Kb.Tcs.BonsaiLeafHiddenFringe
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder

/-!
# bonsai_terminal_leaf_width

Topic: combinatorics   Node: f76eb4437176

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. IN-2536. Terminal quotients and pole means, experiments 70064, 79915, 79933 and 80108.

For equal-size induced forests with at most L leaves each, let their sample forms differ by (Y−X)W. If all nonzero integer linear combinations of the Y rows have the same support mean, the X exponents of W span at most 2K whenever L≤K+b+1 and b(b+1)/2≤K.
-/

namespace BonsaiCentroid
open Finset Polynomial
noncomputable section
open scoped Classical
variable {n : ℕ} {A B : Fin n → Fin n → Prop} {U V : Finset (Fin n)} {W : Table}
lemma unit_form (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :
    (BonsaiLeaf.form A U).eval 1 = X^U.card := by
  rw [BonsaiLeaf.form,eval_finsetSum,Finset.sum_eq_single_of_mem ∅ (by simp)]
  · simp [BonsaiLeaf.term,BonsaiLeaf.miss]
  · intro S _ h
    simp [BonsaiLeaf.term,h]

lemma axes (size : U.card = V.card)
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V) :
    W.eval 1 = 0 ∧ ∀ i, (W.coeff i).eval 1 = 0 := by
  constructor
  · have c := congrArg (Polynomial.eval (1 : ℤ[X])) fac
    rw [eval_mul,eval_sub,eval_X,eval_C,eval_sub,unit_form,unit_form,size,sub_self] at c
    exact (mul_eq_zero.mp c).resolve_left (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (show (X-1 : ℤ[X]) ≠ 0 by simpa using X_sub_C_ne_zero (1:ℤ)))))
  · have c := congrArg BonsaiChain.collapse fac
    rw [map_sub,map_mul,BonsaiChain.lowForm,BonsaiChain.lowForm,size,sub_self] at c
    have h : BonsaiChain.collapse (X - C X) ≠ 0 := by
      simp only [BonsaiChain.collapse,coe_mapRingHom,Polynomial.map_sub,map_X,map_C]
      exact X_sub_C_ne_zero _
    have cw := (mul_eq_zero.mp c).resolve_left h
    intro i
    have e := congrArg (fun f : ℤ[X] => f.coeff i) cw
    change (Polynomial.map (evalRingHom (1:ℤ)) W).coeff i = (0:ℤ[X]).coeff i at e
    rw [coeff_map,coeff_zero] at e
    exact e
end
end BonsaiCentroid

open Polynomial BonsaiCentroid in
theorem bonsai_terminal_leaf_width
    {n : ℕ} {A B : Fin n → Fin n → Prop} (ha : is_bonsai_ancestor_order A)
    (hb : is_bonsai_ancestor_order B) {U V : Finset (Fin n)} (size : U.card = V.card)
    (W : Polynomial (Polynomial ℤ)) (L K b : ℕ)
    (hl : (BonsaiLeaf.tips A U).card ≤ L) (hr : (BonsaiLeaf.tips B V).card ≤ L)
    (budget : b*(b+1)/2 ≤ K) (cut : L ≤ K+b+1)
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V)
    (t : tie W) : ∀ j ∈ poles W, ∀ k ∈ poles W, j ≤ k + 2*K := by
  apply bonsai_terminal_center_width W U.card L K b _ (axes size fac).1 budget cut t
  intro i j h
  exact BonsaiIdeals.band ha hb size hl hr fac h
