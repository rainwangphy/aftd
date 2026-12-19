import AFTD.Prelude
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePartStrictAntitone
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePart
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# even_normal_quadrature_single_moment_defect

Topic: online_algorithms   Node: 450f1da3c2ab

Provenance: helper lemma. Helper for OP-3053, using AFTD's exact Poisson reduction for OP-3532 and standard normal quadrature (DLMF §3.5(v)).

For each positive integer r there is a positive finite rule giving the order-2r normal quadrature positive-part value and matching the standard normal moments through degree 4r+1 except for a nonnegative deficit at degree 4r.
-/

open Finset Polynomial
set_option maxHeartbeats 2000000

namespace PB2292

theorem mon (d : ℕ) : in1545_L (X^d) = in1545_mom d := by
  simpa only [monomial_one_right_eq_X_pow,mul_one] using in1545_L_monomial d 1

theorem high (t : ℕ) (ht : 1 ≤ t) :
    ∃ x w : Fin t → ℝ, Function.Injective x ∧ (∀ i, 0 < w i) ∧
      ∀ j : Fin t, ∑ i, w i * x i ^ j.val = in1545_mom j.val := by
  classical
  obtain ⟨s,hs,h⟩ := in1545_hermite_roots t
  obtain ⟨ne,ex⟩ := in1545_gauss t ht s hs h
  let e := (Fintype.equivFinOfCardEq (show Fintype.card s = t by simpa using hs)).symm
  let H := (hermite t).map (Int.castRingHom ℝ)
  let W (z : ℝ) := (t.factorial:ℝ) / ((derivative H).eval z)^2
  refine ⟨fun i => (e i).val,fun i => W (e i).val,
    fun i j h => e.injective (Subtype.ext h),?_,?_⟩
  · intro i
    have hn : (derivative H).eval (e i).val ≠ 0 := ne _ (e i).property
    dsimp [W]
    positivity
  intro j
  rw [← mon,ex _ (by rw [natDegree_X_pow]; omega)]
  simp only [eval_pow,eval_X]
  rw [e.sum_comp (fun i => W i.val * i.val ^ j.val)]
  exact sum_coe_sort s (fun z => W z * z ^ j.val)

end PB2292

theorem even_normal_quadrature_single_moment_defect (r : ℕ) (hr : 1 ≤ r) :
    ∃ (R : Finset ℝ) (w : ℝ → ℝ) (D : ℝ), (∀ z ∈ R, 0 < w z) ∧ 0 ≤ D ∧
      (∑ z ∈ R, w z * max 0 z) = even_normal_quadrature_positive_part r ∧
      ∀ j ≤ 4*r+1, (∑ z ∈ R, w z * z^j) + (if j = 4*r then D else 0) = in1545_mom j := by
  classical
  let H := (hermite (2*r)).map (Int.castRingHom ℝ)
  let w (z : ℝ) := ((2*r).factorial:ℝ) / ((derivative H).eval z)^2
  have hmon : H.Monic := (hermite_monic _).map _
  have hdeg : H.natDegree = 2*r := by
    unfold H; rw [ (hermite_monic (2*r)).natDegree_map]; exact natDegree_hermite
  let R := H.roots.toFinset
  have root : ∀ z ∈ R, H.eval z = 0 := fun z hz =>
    (mem_roots hmon.ne_zero).1 (Multiset.mem_toFinset.1 hz)
  have mem : ∀ z, H.eval z = 0 → z ∈ R := fun z hz =>
    Multiset.mem_toFinset.2 ((mem_roots hmon.ne_zero).2 hz)
  have card : R.card = 2*r := by
    obtain ⟨s,hs,hz⟩ := in1545_hermite_roots (2*r)
    apply le_antisymm
    · exact (Multiset.toFinset_card_le _).trans ((card_roots' H).trans_eq hdeg)
    · rw [← hs]; exact card_le_card (fun z hzs => mem z (hz z hzs))
  obtain ⟨ne,ex⟩ := in1545_gauss (2*r) (by omega) R card root
  have pos (z) (hz : z ∈ R) : 0 < w z := by
    have hn : (derivative H).eval z ≠ 0 := ne z hz
    unfold w
    positivity
  have err : 0 ≤ in1545_L (H^2) := by
    obtain ⟨s,hs,hz⟩ := in1545_hermite_roots (4*r+1)
    obtain ⟨_,ex'⟩ := in1545_gauss (4*r+1) (by omega) s hs hz
    rw [ex' _ (by rw [natDegree_pow,hdeg]; omega)]
    exact sum_nonneg (fun z _ => by rw [eval_pow]; positivity)
  refine ⟨R,w,in1545_L (H^2),pos,err,?_,?_⟩
  · rw [in1545_enq_eq, sum_filter]
    exact sum_congr rfl fun z _ => by
      change w z * max 0 z = if 0 < z then w z * z else 0
      split_ifs with h
      · rw [max_eq_right h.le]
      · rw [max_eq_left (not_lt.mp h),mul_zero]
  intro j hj
  split_ifs with he
  · subst j
    have h2 : IsMonicOfDegree (H^2) (4*r) :=
      ⟨by rw [natDegree_pow,hdeg]; ring,hmon.pow _⟩
    have hx : IsMonicOfDegree (X^(4*r):ℝ[X]) (4*r) := ⟨natDegree_X_pow _,monic_X_pow _⟩
    have low : (X^(4*r)-H^2).natDegree < 2*(2*r) :=
      (IsMonicOfDegree.natDegree_sub_lt (by omega) hx h2).trans_eq (by ring)
    have rule := ex _ low
    rw [map_sub,PB2292.mon] at rule
    rw [← eq_sub_iff_add_eq,rule]
    exact sum_congr rfl fun z hz => by
      rw [eval_sub,eval_pow,eval_X,eval_pow,root z hz]
      simp [w,H]
  rw [add_zero]
  by_cases small : j < 4*r
  · rw [← PB2292.mon,ex _ (by rw [natDegree_X_pow]; omega)]
    simp only [eval_pow,eval_X,w,H]
  have odd : Odd j := ⟨2*r,by omega⟩
  have G : ∀ m : ℕ, in1545_mom (2*m+1) = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2*(m+1)+1 = 2*m+1+2 by ring,in1545_mom,ih,mul_zero]
  have zG : in1545_mom j = 0 := by rw [show j = 2*(2*r)+1 by omega,G]
  have sym (z) (hz : z ∈ R) : -z ∈ R := mem _ (by
    unfold H; rw [in1545_hermite_eval_neg,root z hz,mul_zero])
  have ws (z : ℝ) : w (-z) = w z := by
    unfold w H
    obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*r ≠ 0 by omega)
    rw [hp,in1545_hermite_derivative,eval_mul,eval_mul,eval_C,eval_C,
      in1545_hermite_eval_neg]
    rcases Nat.even_or_odd p with ev|od
    · rw [ev.neg_one_pow]; ring
    · rw [od.neg_one_pow]; ring
  have flip : (∑ z ∈ R, w z * z^j) = ∑ z ∈ R, -(w z * z^j) := by
    refine sum_nbij' (fun z => -z) (fun z => -z) sym sym (fun z _ => neg_neg z)
      (fun z _ => neg_neg z) ?_
    intro z _
    rw [ws,odd.neg_pow]; ring
  rw [sum_neg_distrib] at flip
  rw [zG]
  linarith only [flip]
