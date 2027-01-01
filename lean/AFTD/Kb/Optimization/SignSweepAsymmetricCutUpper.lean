import AFTD.Prelude
import AFTD.Kb.Optimization.SignSweepCutDeviation
import AFTD.Kb.GameTheoryEconomics.IsSubmodular
import AFTD.Kb.Optimization.SubmodularSignSweep

/-!
# sign_sweep_asymmetric_cut_upper

Topic: submodular   Node: fe222c7bfe28

Provenance: helper lemma. OP-4635, IN-3594. New upper bound for the question after Lemma 3.8 of arXiv:2612.43047, motivated by the two-type calculation in the OP-4635 trail and the asymmetric cuts in experiment 98370. See also experiment 98371.

For each c>2√3−3 there exists a finite nonnegative submodular function with positive maximum for which SignSweep on a uniform permutation has expected value strictly less than c times the maximum.
-/

namespace SS
lemma params (c : ℝ) (hc : 2*Real.sqrt 3-3 < c) :
    ∃ (m : ℕ) (a b t : ℝ), 0 < (m:ℝ) ∧ 1 ≤ t ∧ t ≤ a ∧ t ≤ b ∧ a+b = m ∧
      4*(m:ℝ)^2 ≤ t^3 ∧ a^2+b^2-a*b+(m:ℝ)*(4*t+4*t) < c*(a*m) := by
  let r := 2*Real.sqrt 3-3
  let e := min (1/10:ℝ) ((c-r)/32)
  have ep : 0 < e := lt_min (by norm_num) (div_pos (sub_pos.mpr hc) (by norm_num))
  have es : e ≤ 1/10 := min_le_left _ _
  have er : e ≤ (c-r)/32 := min_le_right _ _
  obtain ⟨m, hm⟩ := exists_nat_gt (max (4/e^3) (1/e))
  obtain ⟨big, small⟩ := max_lt_iff.mp hm
  have mp : 0 < (m : ℝ) := (by positivity : 0 < (1:ℝ)/e).trans small
  have t1 : 1 ≤ e*m := by
    rw [mul_comm]
    exact ((div_lt_iff₀ ep).mp small).le
  have size : 4*(m:ℝ)^2 ≤ (e*m)^3 := by
    have p := (div_lt_iff₀ (pow_pos ep 3)).mp big
    linarith only [mul_lt_mul_of_pos_right p (pow_pos mp 2)]
  let a : ℝ := m * Real.sqrt 3 / 3
  let b : ℝ := m - a
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have sl : 3/2 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have su : Real.sqrt 3 < 2 := by nlinarith
  have al : (m:ℝ)/2 < a := by unfold a; linarith only [mul_lt_mul_of_pos_left sl mp]
  have au : a < 2*(m:ℝ)/3 := by unfold a; linarith only [mul_lt_mul_of_pos_left su mp]
  have et := mul_le_mul_of_nonneg_right es mp.le
  refine ⟨m,a,b,e*m,mp,t1,by linarith,by unfold b; linarith,by unfold b; ring,size,?_⟩
  have eq : a^2 + b^2 - a*b = r*(a*m) := by
    unfold b a r
    linear_combination -(m:ℝ)^2 / 3 * sq
  rw [eq]
  have dif : 0 < c-r := sub_pos.mpr hc
  linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left al dif) mp,
    mul_le_mul_of_nonneg_right er (sq_nonneg (m:ℝ)), mul_pos ep (pow_pos mp 2)]

lemma posScore {n : ℕ} (A B : Finset (Fin n)) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (eq : a+b = A.card) (ab : B.card = A.card)
    (S : Finset (Fin n)) : 0 ≤ score A B a b S := by
  have x : ((S ∩ A).card:ℝ) ≤ a+b := by
    rw [eq]
    exact_mod_cast Finset.card_le_card (show S ∩ A ⊆ A from Finset.inter_subset_right)
  have y : ((S ∩ B).card:ℝ) ≤ a+b := by
    rw [eq, ← ab]
    exact_mod_cast Finset.card_le_card (show S ∩ B ⊆ B from Finset.inter_subset_right)
  unfold score
  apply le_of_mul_le_mul_left _ (add_pos ha hb)
  linarith only [mul_nonneg (mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) (S ∩ A).card))
    (sub_nonneg.mpr y), mul_nonneg (mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) (S ∩ B).card))
    (sub_nonneg.mpr x)]
end SS
open Finset SS

theorem sign_sweep_asymmetric_cut_upper :
    ∀ c : ℝ, 2 * Real.sqrt 3 - 3 < c →
      ∃ (n : ℕ) (f : Finset (Fin n) → ℝ),
        (∀ S, 0 ≤ f S) ∧ is_submodular f ∧ (∃ S, 0 < f S) ∧
        ((∑ π : Equiv.Perm (Fin n), f (submodular_sign_sweep f π)) / (Nat.factorial n : ℝ)) <
          c * Finset.univ.sup' Finset.univ_nonempty f := by
  intro c hc
  obtain ⟨m,a,b,t,mp,t1,ta,tb,eq,size,small⟩ := params c hc
  let n := 2*m
  let A := univ.filter (fun i : Fin n => i.val < m)
  let B := Aᶜ
  have ca : A.card = m := by
    unfold A
    rw [Fin.card_filter_val_lt]
    exact min_eq_right (by unfold n; omega)
  have cb : B.card = m := by
    unfold B
    rw [card_compl, Fintype.card_fin, ca]
    unfold n
    omega
  have ap : 0 < a := by linarith
  have bp : 0 < b := by linarith
  have cp : 0 < c := by
    have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg 3]
  let f := SS.score A B a b
  have fA : f A = a*m := by
    simp [f, SS.score, B, inter_compl, ca]
  refine ⟨n, f, posScore A B a b ap bp (by rw [ca]; exact eq) (by rw [ca,cb]),
    SS.sub A B rfl a b, ⟨A, by rw [fA]; exact mul_pos ap mp⟩, ?_⟩
  let T (π : Equiv.Perm (Fin n)) := submodular_sign_sweep f π
  let X (π : Equiv.Perm (Fin n)) := ((T π ∩ A).card : ℝ)
  let Y (π : Equiv.Perm (Fin n)) := ((T π ∩ B).card : ℝ)
  let N := (Nat.factorial n : ℝ)
  have np : 0 < N := by unfold N; positivity
  have u : (∑ π, |X π - a|) ≤ N * (4*t) := by
    exact sign_sweep_cut_deviation A B rfl (by rw [ca]) a b t t1 ta
      (by rw [ca]; linarith) (by rw [ca]; exact size)
  have v : (∑ π, |Y π - b|) ≤ N * (4*t) := by
    unfold Y T f
    rw [swapScore A B a b]
    exact sign_sweep_cut_deviation B A (by simp [B]) (by rw [cb]) b a t t1 tb
      (by rw [cb]; linarith) (by rw [cb]; exact size)
  have estimate (π : Equiv.Perm (Fin n)) :
      f (T π) ≤ a^2+b^2-a*b + (m:ℝ)*(|X π-a|+|Y π-b|) := by
    apply scorebound ap.le bp.le eq (by positivity)
    exact_mod_cast (card_le_card (show T π ∩ B ⊆ B from inter_subset_right)).trans_eq cb
  have mx := le_sup' (s := (univ : Finset (Finset (Fin n)))) f (mem_univ A)
  rw [fA] at mx
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left mx cp.le)
  apply (div_lt_iff₀ np).mpr
  refine lt_of_le_of_lt (sum_le_sum (fun π _ => estimate π)) ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, sum_add_distrib]
  refine lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add u v) mp.le)) ?_
  unfold N at np ⊢
  linarith only [mul_lt_mul_of_pos_left small np]
