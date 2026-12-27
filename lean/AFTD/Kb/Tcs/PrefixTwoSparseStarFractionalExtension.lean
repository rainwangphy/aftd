import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseFractionalTwoRows

/-!
# prefix_two_sparse_star_fractional_extension

Topic: combinatorics   Node: 4b733b69773f

Provenance: original. Related work: OP-4561, IN-2865. Sufficient condition for the arbitrary-weight star case of the prefix question in section 6 of https://www.cs.toronto.edu/~nisarg/papers/prefix-beck-fiala.pdf. The one-sided transfer formulation is motivated by arXiv:2202.02217 section 4. See experiments 81212 and 81228 for sample linear programs and the one-step reweighting.

Let n times be labeled by d leaves numbered from zero. Give hub weights v_j for each stage j=0,…,d and leaf weights b, all bounded by 1/2 in absolute value. Fix H≥0 and q<1. For j<d let P_l be the vector of v_j restricted to times before l on leaves less than j, zero elsewhere. Define F_k similarly using v_(j+1) and cut k. Let Y_k,Z_k be the vectors of v_(j+1),b restricted to times before k on leaf j. For each stage suppose some real n by n matrix M has every row of l1 norm at most one, and at every natural cut k each of F_k + MᵀY_k and MᵀZ_k is within l1 distance H of a linear combination of P_0,…,P_n with coefficient l1 norm at most q. Then signs can be chosen for all n times so that every signed prefix for v_d and each signed prefix for b restricted to any one leaf has absolute value at most (H+2)/(1−q).
-/

open Finset

private theorem pf_dual {n : ℕ} (s f : Fin n → ℝ)
    (hs : ∀ t, |s t| ≤ 1) : |∑ t, s t * f t| ≤ ∑ t, |f t| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hs t) (abs_nonneg (f t))

private theorem pf_step {n : ℕ} (s z f g : Fin n → ℝ)
    (h : Fin (n+1) → Fin n → ℝ) (M : Fin n → Fin n → ℝ)
    (c : Fin (n+1) → ℝ) (H q : ℝ) (hh : 0 ≤ H) (hq : q < 1)
    (hs : ∀ t, |s t| ≤ 1) (hc : (∑ k, |c k|) ≤ q)
    (hf : ∀ k, |∑ t, s t * h k t| ≤ ((H+2)/(1-q)))
    (hm : (∑ u, |f u + (∑ t, M t u * g t) - (∑ k, c k * h k u)|) ≤ H)
    (hz : |∑ t, (z t - ∑ u, M t u * s u) * g t| ≤ 2) :
    |(∑ t, s t * f t) + (∑ t, z t * g t)| ≤ ((H+2)/(1-q)) := by
  have a := (pf_dual s (fun u => f u + (∑ t, M t u * g t) - (∑ k, c k * h k u)) hs).trans hm
  have comp : 0 < 1-q := sub_pos.mpr hq
  have b : |∑ k, c k * ∑ t, s t * h k t| ≤ q * ((H+2)/(1-q)) := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ ((H+2)/(1-q)))))
    rw [sum_mul]
    refine sum_le_sum fun k _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf k) (abs_nonneg _)
  have idn : (∑ t, s t * f t) + (∑ t, z t * g t) =
      (∑ u, s u * (f u + (∑ t, M t u * g t) - (∑ k, c k * h k u))) +
      (∑ t, (z t - ∑ u, M t u * s u) * g t) + (∑ k, c k * ∑ t, s t * h k t) := by
    have idm : (∑ u, s u * ∑ t, M t u * g t) = ∑ t, (∑ u, M t u * s u) * g t := by
      simp_rw [mul_sum,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
      ring
    have q : (∑ u, s u * ∑ k, c k * h k u) = ∑ k, c k * ∑ t, s t * h k t := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
    simp only [mul_sub,mul_add,sub_mul,sum_sub_distrib,sum_add_distrib]
    rw [idm,q]
    ring
  rw [idn]
  refine (abs_add_le _ _).trans ?_
  have bind := div_mul_cancel₀ (H+2) comp.ne'
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add a hz)) b).trans (by linarith only [bind])

theorem prefix_two_sparse_star_fractional_extension {n d : ℕ}
    (e : Fin n → Fin d) (v : ℕ → Fin n → ℝ) (b : Fin n → ℝ)
    (hv : ∀ j ≤ d, ∀ t, |v j t| ≤ 1/2) (hb : ∀ t, |b t| ≤ 1/2)
    (H q : ℝ) (hh : 0 ≤ H) (hq : q < 1)
    (cert : ∀ j < d, ∃ M : Fin n → Fin n → ℝ,
      (∀ t, (∑ u, |M t u|) ≤ 1) ∧
      ∀ k : ℕ, ∃ c r : Fin (n+1) → ℝ,
        (∑ l, |c l|) ≤ q ∧ (∑ l, |r l|) ≤ q ∧
        (∑ u, |(if (e u).val < j ∧ u.val < k then v (j+1) u else 0) +
          (∑ t, M t u * (if (e t).val = j ∧ t.val < k then v (j+1) t else 0)) -
          (∑ l, c l * (if (e u).val < j ∧ u.val < l.val then v j u else 0))|) ≤ H ∧
        (∑ u, |(∑ t, M t u * (if (e t).val = j ∧ t.val < k then b t else 0)) -
          (∑ l, r l * (if (e u).val < j ∧ u.val < l.val then v j u else 0))|) ≤ H) :
    ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
      ∀ k : ℕ, |∑ t : Fin n, if t.val < k then s t * v d t else 0| ≤ ((H+2)/(1-q)) ∧
        ∀ i : Fin d, |∑ t : Fin n, if e t = i ∧ t.val < k then s t * b t else 0| ≤ ((H+2)/(1-q)) := by
  let old (j k : ℕ) (a : Fin n → ℝ) (t : Fin n) :=
    if (e t).val < j ∧ t.val < k then a t else 0
  let part (j k : ℕ) (a : Fin n → ℝ) (t : Fin n) :=
    if (e t).val = j ∧ t.val < k then a t else 0
  have aux (j : ℕ) (hj : j ≤ d) :
      ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
        ∀ k : ℕ, |∑ t, s t * old j k (v j) t| ≤ ((H+2)/(1-q)) ∧
          ∀ i < j, |∑ t, s t * part i k b t| ≤ ((H+2)/(1-q)) := by
    induction j with
    | zero =>
      refine ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩
      intro k
      have cmp : 0 < 1-q := sub_pos.mpr hq
      refine ⟨?_, fun i hi => by omega⟩
      simp only [old,Nat.not_lt_zero,false_and,if_false,mul_zero,sum_const_zero,abs_zero]
      positivity
    | succ j ih =>
      obtain ⟨s,hs,prev⟩ := ih (by omega)
      obtain ⟨M,row,fit⟩ := cert j hj
      have l (t) : |s t| ≤ 1 := by rcases hs t with w|w <;> simp [w]
      let x (t : Fin n) := ∑ u, M t u * s u
      let a (t : Fin n) := if (e t).val = j then v (j+1) t else 0
      let w (t : Fin n) := if (e t).val = j then b t else 0
      have xa (t) : |a t| ≤ 1/2 := by
        unfold a
        split
        · exact hv _ hj t
        · norm_num
      have xw (t) : |w t| ≤ 1/2 := by
        unfold w
        split
        · exact hb t
        · norm_num
      have xx (t) : |x t| ≤ 1 := by
        unfold x
        simp_rw [mul_comm _ (s _)]
        exact (pf_dual s (M t) l).trans (row t)
      obtain ⟨z,hz,round⟩ := prefix_two_sparse_fractional_two_rows a w x xa xw xx
      let S (t : Fin n) := if (e t).val = j then z t else s t
      refine ⟨S, fun t => ?_, ?_⟩
      · unfold S
        split
        · exact hz t
        · exact hs t
      intro k
      obtain ⟨c,r,hc,hr,fit1,fit2⟩ := fit k
      let P (i : Fin (n+1)) := old j i.val (v j)
      have bd (i) : |∑ t, s t * P i t| ≤ ((H+2)/(1-q)) := (prev _).1
      have tr (g : Fin n → ℝ) :
          (∑ t, (z t - x t) * part j k g t) =
          ∑ t ∈ univ.filter (fun t : Fin n => t.val < k),
            (z t - x t) * (if (e t).val = j then g t else 0) := by
        rw [sum_filter]
        refine sum_congr rfl ?_
        intro t _
        by_cases o : t.val < k <;> simp [part,o]
      have h1 : |∑ t, (z t - x t) * part j k (v (j+1)) t| ≤ 2 := by
        rw [tr]
        exact (round k).1
      have h2 : |∑ t, (z t - x t) * part j k b t| ≤ 2 := by
        rw [tr]
        exact (round k).2
      refine ⟨?_,?_⟩
      · have eq : (∑ t, S t * old (j+1) k (v (j+1)) t) =
            (∑ t, s t * old j k (v (j+1)) t) + (∑ t, z t * part j k (v (j+1)) t) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl ?_
          intro t _
          unfold S old part
          split_ifs <;> first | omega | ring
        rw [eq]
        exact pf_step s z (old j k (v (j+1))) (part j k (v (j+1))) P M c H q hh hq l hc bd fit1 h1
      intro i hi
      by_cases u : i = j
      · subst i
        have eq : (∑ t, S t * part j k b t) = (∑ t, z t * part j k b t) := by
          refine sum_congr rfl fun t _ => ?_
          by_cases p : (e t).val = j <;> simp [part,S,p]
        rw [eq]
        have g : (∑ u, |(0:ℝ) + (∑ t, M t u * part j k b t) - (∑ q, r q * P q u)|) ≤ H := by
          simpa only [zero_add] using fit2
        simpa only [mul_zero,sum_const_zero,zero_add] using
          pf_step s z (fun _ => 0) (part j k b) P M r H q hh hq l hr bd g h2
      have eq : (∑ t, S t * part i k b t) = ∑ t, s t * part i k b t := by
        refine sum_congr rfl fun t _ => ?_
        by_cases p : (e t).val = j <;> simp [part,S,p,Ne.symm u]
      rw [eq]
      exact (prev k).2 i (by omega)
  obtain ⟨s,hs,u⟩ := aux d le_rfl
  refine ⟨s,hs,fun k => ⟨?_,fun i => ?_⟩⟩
  · simpa only [old,Fin.isLt,true_and,mul_ite,mul_zero] using (u k).1
  · simpa only [part,Fin.val_inj,mul_ite,mul_zero] using (u k).2 i.val i.isLt
