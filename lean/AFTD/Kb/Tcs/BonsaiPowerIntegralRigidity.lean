import AFTD.Prelude
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_power_integral_rigidity

Topic: combinatorics   Node: 7df71326c00b

Provenance: helper lemma. OP-3598. Analytic separation step for bonsai_repeated_forest_rigidity. Inspired by experiment 66167.

Let P and Q be real polynomials that are nondecreasing and at least one on [0,1]. If for arbitrarily large natural numbers k the absolute difference between the integrals of their kth powers is at most C(k+1) for a fixed C, then P equals Q.
-/

namespace BonsaiPowerGap
open Polynomial Filter Topology MeasureTheory
open scoped Classical
noncomputable section

private theorem large (a b c C : ℝ) (ha : 1 < a) (hb : 0 < b) (h : b < a) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, C * ((k:ℝ)+1) + b^k < c*a^k := by
  have x := tendsto_pow_const_div_const_pow_of_one_lt 1 ha
  have y := tendsto_pow_const_div_const_pow_of_one_lt 0 ha
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb.le (by linarith) : 0 ≤ b/a)
    ((div_lt_one (by linarith : 0 < a)).mpr h)
  have lim : Tendsto (fun k : ℕ => C * (((k:ℝ)+1) / a^k) + (b/a)^k) atTop (𝓝 0) := by
    simpa only [pow_one,pow_zero,← add_div,add_zero,mul_zero] using
      (((x.add y).const_mul C).add z)
  filter_upwards [lim.eventually (gt_mem_nhds hc)] with k hk
  change C * (((k:ℝ)+1) / a^k) + (b/a)^k < c at hk
  rw [div_pow,← mul_div_assoc,← add_div,div_lt_iff₀ (by positivity)] at hk
  exact hk

private theorem dominates {f g : ℝ → ℝ} (fc : Continuous f) (gc : Continuous g)
    (p : ∀ x ∈ Set.Icc (0:ℝ) 1, 1 ≤ f x) (q : ∀ x ∈ Set.Icc (0:ℝ) 1, 1 ≤ g x)
    (pm : MonotoneOn f (Set.Icc (0:ℝ) 1)) (qm : MonotoneOn g (Set.Icc (0:ℝ) 1))
    {b : ℝ} (b0 : 0 < b) (b1 : b < 1) (gt : ∀ x ∈ Set.Ico b 1, g x < f x)
    (C : ℝ) : ∀ᶠ k : ℕ in atTop, C*((k:ℝ)+1) <
      (∫ x in (0:ℝ)..1, (f x)^k) - (∫ x in (0:ℝ)..1, (g x)^k) := by
  let c := ∫ x in b..1, f x - g x
  have ci := (fc.sub gc).intervalIntegrable b 1 (μ:=volume)
  have cp : 0 < c := intervalIntegral.intervalIntegral_pos_of_pos_on ci
    (fun x hx => sub_pos.mpr (gt x ⟨hx.1.le,hx.2⟩)) b1
  have bt : b ∈ Set.Icc (0:ℝ) 1 := ⟨b0.le,b1.le⟩
  have g0 := q b bt
  have fg := gt b ⟨le_rfl,b1⟩
  have f0 := g0.trans_lt fg
  filter_upwards [large _ _ _ C f0 (zero_lt_one.trans_le g0) fg
    (div_pos cp (zero_lt_one.trans f0)),eventually_ge_atTop 1] with k hk hk'
  let u := fun x => f x ^ k - g x ^ k
  have uc : Continuous u := (fc.pow k).sub (gc.pow k)
  have i : - (g b)^k ≤ ∫ x in (0:ℝ)..b, u x := by
    calc
      _ ≤ ∫ _x in (0:ℝ)..b, - (g b)^k := by
        rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
        nlinarith [pow_nonneg (zero_le_one.trans g0) k]
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on b0.le intervalIntegrable_const
          (uc.intervalIntegrable _ _) ?_
        intro x hx
        have d : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans b1.le⟩
        have a := pow_nonneg (zero_le_one.trans (p _ d)) k
        have e := pow_le_pow_left₀ (zero_le_one.trans (q _ d)) (qm d bt hx.2) k
        unfold u
        linarith
  have j : (c/f b)*(f b)^k ≤ ∫ x in b..1, u x := by
    have lo := zero_lt_one.trans f0
    calc
      _ = ∫ x in b..1, (f x - g x) * (f b)^(k-1) := by
        rw [intervalIntegral.integral_mul_const]
        change _ = c * _
        conv_lhs => arg 2; rw [← Nat.sub_add_cancel hk',pow_succ]
        field_simp
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo b1.le
          (ci.mul_const _) (uc.intervalIntegrable _ _) ?_
        intro x hx
        have d : x ∈ Set.Icc (0:ℝ) 1 := ⟨b0.le.trans hx.1.le,hx.2.le⟩
        have gx := zero_le_one.trans (q x d)
        have ff := gt x ⟨hx.1.le,hx.2⟩
        calc
          _ ≤ (f x - g x) * (f x)^(k-1) := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ lo.le (pm bt d hx.1.le) _) (sub_nonneg.mpr ff.le)
          _ = (f x)^(k-1+1) - g x * (f x)^(k-1) := by rw [pow_succ']; ring
          _ ≤ _ := by
            unfold u
            rw [Nat.sub_add_cancel hk']
            apply sub_le_sub_left
            have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ gx ff.le (k-1)) gx
            rw [← pow_succ',Nat.sub_add_cancel hk'] at e
            exact e
  rw [← intervalIntegral.integral_sub (f:=fun x => (f x)^k) (g:=fun x => (g x)^k)
      ((fc.pow k).intervalIntegrable _ _) ((gc.pow k).intervalIntegrable _ _)]
  change _ < ∫ x in (0:ℝ)..1, u x
  rw [← intervalIntegral.integral_add_adjacent_intervals (uc.intervalIntegrable 0 b)
    (uc.intervalIntegrable b 1)]
  linarith

private theorem stable {f g : ℝ → ℝ} (fc : Continuous f) (gc : Continuous g)
    {b : ℝ} (h : g b < f b) (ne : ∀ t ∈ Set.Ico b 1, f t ≠ g t) :
    ∀ t ∈ Set.Ico b 1, g t < f t := by
  intro t ht
  by_contra! e
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' ht.1 (fc.sub gc).continuousOn
    (show (0:ℝ) ∈ Set.Icc (f t-g t) (f b-g b) from ⟨sub_nonpos.mpr e,sub_nonneg.mpr h.le⟩)
  exact ne x ⟨hx.1,hx.2.trans_lt ht.2⟩ (sub_eq_zero.mp he)

private theorem result (P Q : Polynomial ℝ) (C : ℝ)
    (p : ∀ x ∈ Set.Icc (0:ℝ) 1, 1 ≤ P.eval x)
    (q : ∀ x ∈ Set.Icc (0:ℝ) 1, 1 ≤ Q.eval x)
    (pm : MonotoneOn (fun x => P.eval x) (Set.Icc (0:ℝ) 1))
    (qm : MonotoneOn (fun x => Q.eval x) (Set.Icc (0:ℝ) 1))
    (he : ∀ L : ℕ, ∃ k : ℕ, L ≤ k ∧
      |(∫ x in (0:ℝ)..1, (P.eval x)^k) - (∫ x in (0:ℝ)..1, (Q.eval x)^k)| ≤ C*(k+1)) :
    P = Q := by
  by_contra h
  have fs : {x : ℝ | P.eval x = Q.eval x}.Finite :=
    Set.not_infinite.mp (fun hi => h (Polynomial.eq_of_infinite_eval_eq _ _ hi))
  let S := (fs.toFinset.filter (fun x => x < 1)) ∪ {0}
  have sn : S.Nonempty := ⟨0,Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  have mx : S.max' sn < 1 := by
    rcases Finset.mem_union.mp (S.max'_mem sn) with u|u
    · exact (Finset.mem_filter.mp u).2
    · rw [Finset.mem_singleton.mp u]; norm_num
  obtain ⟨b,lb,ub⟩ := exists_between mx
  have b0 : 0 < b := lt_of_le_of_lt
    (Finset.le_max' S 0 (Finset.mem_union_right _ (Finset.mem_singleton_self _))) lb
  have ne (x : ℝ) (hx : x ∈ Set.Ico b 1) : P.eval x ≠ Q.eval x := by
    intro e
    have xs : x ∈ S := Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨fs.mem_toFinset.mpr e,hx.2⟩)
    exact (lt_of_lt_of_le lb hx.1).not_ge (Finset.le_max' S x xs)
  have P' : Continuous (fun x => P.eval x) := P.continuous
  have Q' : Continuous (fun x => Q.eval x) := Q.continuous
  rcases (ne b ⟨le_rfl,ub⟩).lt_or_gt with u|u
  · have t := dominates Q' P' q p qm pm b0 ub
      (stable Q' P' u (fun x hx => (ne x hx).symm)) C
    obtain ⟨L,hL⟩ := eventually_atTop.1 t
    obtain ⟨k,hk,e⟩ := he L
    have z := (abs_le.mp e).1
    linarith [hL k hk]
  · have t := dominates P' Q' p q pm qm b0 ub (stable P' Q' u ne) C
    obtain ⟨L,hL⟩ := eventually_atTop.1 t
    obtain ⟨k,hk,e⟩ := he L
    exact (hL k hk).not_ge (abs_le.mp e).2
end
end BonsaiPowerGap

theorem bonsai_power_integral_rigidity (P Q : Polynomial ℝ) (C : ℝ)
    (p : ∀ x ∈ Set.Icc (0:ℝ) 1, 1 ≤ P.eval x)
    (q : ∀ x ∈ Set.Icc (0:ℝ) 1, 1 ≤ Q.eval x)
    (pm : MonotoneOn (fun x => P.eval x) (Set.Icc (0:ℝ) 1))
    (qm : MonotoneOn (fun x => Q.eval x) (Set.Icc (0:ℝ) 1))
    (he : ∀ L : ℕ, ∃ k : ℕ, L ≤ k ∧
      |(∫ x in (0:ℝ)..1, (P.eval x)^k) - (∫ x in (0:ℝ)..1, (Q.eval x)^k)| ≤ C*(k+1)) :
    P = Q := by
  exact BonsaiPowerGap.result P Q C p q pm qm he
