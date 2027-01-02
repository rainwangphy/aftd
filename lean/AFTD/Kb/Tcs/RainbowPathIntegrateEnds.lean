import AFTD.Prelude
import AFTD.Kb.Tcs.IsColorProbabilityGraphon
import AFTD.Kb.Tcs.IsDigraphon
import AFTD.Kb.Tcs.IsGraphon

/-!
# rainbow_path_integrate_ends

Topic: combinatorics   Node: 4f9591682462

Provenance: helper lemma. OP-4899, IN-4004. The palette question after Theorem A of arXiv:2612.51107, p. 2. Measure-theoretic form of the outer-edge reduction in Section 1.

For a colour probability graphon and a prescribed list of d interior colours with two further endpoint colours, integrating out the two end vertices replaces the two outer edge weights by their row means at the first and last interior vertices. This includes d=0 and allows repeated colours.
-/

set_option maxHeartbeats 1600000
open MeasureTheory
noncomputable section
namespace RP

abbrev μ : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)
abbrev V (d : ℕ) : Measure (Fin (d+1) → ℝ) := Measure.pi (fun _ => μ)

instance instProbμ : IsProbabilityMeasure μ := ⟨by simp [μ,Real.volume_Icc]⟩

theorem aeμ : ∀ᵐ z ∂μ, z ∈ Set.Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc

theorem aeV (d : ℕ) : ∀ᵐ x ∂V d, ∀ i, x i ∈ Set.Icc (0:ℝ) 1 :=
  Filter.eventually_all.mpr fun _ => Measure.tendsto_eval_ae_ae.eventually aeμ

variable {d q : ℕ}

def pathWt (W : Fin q → ℝ → ℝ → ℝ) (s : Fin d → Fin q) (x : Fin (d+1) → ℝ) : ℝ :=
  ∏ i : Fin d, W (s i) (x i.castSucc) (x i.succ)

def deg (W : Fin q → ℝ → ℝ → ℝ) (c : Fin q) (z : ℝ) : ℝ := ∫ t, W c z t ∂μ

variable {W : Fin q → ℝ → ℝ → ℝ}

theorem cube_eq (d : ℕ) :
    (volume : Measure (Fin (d+1) → ℝ)).restrict
      (Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1)) = V d :=
  Measure.restrict_pi_pi (fun _ : Fin (d+1) => (volume : Measure ℝ))
    (fun _ => Set.Icc (0:ℝ) 1)

theorem integral_zero (f : (Fin 1 → ℝ) → ℝ) :
    (∫ x, f x ∂V 0) = ∫ z, f (fun _ => z) ∂μ := by
  have hp := (measurePreserving_piUnique (fun _ : Fin 1 => μ)).symm
  exact (hp.integral_comp' f).symm

theorem meas_deg (hW : is_color_probability_graphon q W) (c : Fin q) :
    Measurable (deg W c) :=
  ((hW.1 c).1.2.stronglyMeasurable.integral_prod_right (ν := μ)).measurable

theorem int_row (hW : is_color_probability_graphon q W) (c : Fin q)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : Integrable (W c x) μ := by
  have hm : Measurable (W c x) := (hW.1 c).1.2.comp measurable_prodMk_left
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [aeμ] with y hy
  have h := (hW.1 c).1.1 x y hx hy
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem deg_mem (hW : is_color_probability_graphon q W) (c : Fin q)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : deg W c x ∈ Set.Icc (0:ℝ) 1 := by
  have h : ∀ᵐ y ∂μ, 0 ≤ W c x y ∧ W c x y ≤ 1 :=
    aeμ.mono fun y hy => (hW.1 c).1.1 x y hx hy
  refine ⟨integral_nonneg_of_ae (h.mono fun y hy => hy.1),?_⟩
  have le := integral_mono_ae (int_row hW c hx) (integrable_const (1:ℝ))
    (h.mono fun y hy => hy.2)
  simpa only [deg,integral_const,probReal_univ,one_smul] using le

theorem int_deg (hW : is_color_probability_graphon q W) (c : Fin q) :
    Integrable (deg W c) μ := by
  refine Integrable.of_bound (meas_deg hW c).aestronglyMeasurable 1 ?_
  filter_upwards [aeμ] with x hx
  have h := deg_mem hW c hx
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem sum_deg (hW : is_color_probability_graphon q W)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : ∑ c, deg W c x = 1 := by
  unfold deg
  rw [← integral_finsetSum _ (fun c _ => int_row hW c hx)]
  calc
    _ = ∫ _ : ℝ, (1:ℝ) ∂μ := integral_congr_ae (aeμ.mono fun y hy => hW.2 x y hx hy)
    _ = 1 := by simp

theorem meas_pathWt (hW : is_color_probability_graphon q W) (s : Fin d → Fin q) :
    Measurable (pathWt W s) :=
  Finset.measurable_prod Finset.univ (f := fun i : Fin d => fun x : Fin (d+1) → ℝ =>
    W (s i) (x i.castSucc) (x i.succ)) fun i _ =>
      (hW.1 (s i)).1.2.comp
        (show Measurable (fun x : Fin (d+1) → ℝ => (x i.castSucc,x i.succ)) from
          (measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ))

theorem pathWt_mem (hW : is_color_probability_graphon q W) (s : Fin d → Fin q)
    {x : Fin (d+1) → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
    pathWt W s x ∈ Set.Icc (0:ℝ) 1 := by
  have h (i : Fin d) := (hW.1 (s i)).1.1 _ _ (hx i.castSucc) (hx i.succ)
  exact ⟨Finset.prod_nonneg (fun i _ => (h i).1),
    Finset.prod_le_one (fun i _ => (h i).1) (fun i _ => (h i).2)⟩

theorem int_pathWt (hW : is_color_probability_graphon q W) (s : Fin d → Fin q) :
    Integrable (pathWt W s) (V d) := by
  refine Integrable.of_bound (meas_pathWt hW s).aestronglyMeasurable 1 ?_
  filter_upwards [aeV d] with x hx
  have h := pathWt_mem hW s hx
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem pathWt_cons (a : Fin q) (s : Fin d → Fin q) (z : ℝ) (x : Fin (d+1) → ℝ) :
    pathWt W (Fin.cons a s) (Fin.cons z x) = W a z (x 0) * pathWt W s x := by
  unfold pathWt
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.castSucc_zero',Fin.castSucc_succ]

theorem pathWt_snoc (s : Fin d → Fin q) (b : Fin q) (x : Fin (d+1) → ℝ) (z : ℝ) :
    pathWt W (Fin.snoc s b) (Fin.snoc x z) = pathWt W s x * W b (x (Fin.last d)) z := by
  unfold pathWt
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_last,Fin.snoc_castSucc,Fin.succ_last,← Fin.castSucc_succ]

theorem split_cons {f : (Fin (d+2) → ℝ) → ℝ} (hf : Integrable f (V (d+1))) :
    Integrable (fun x : Fin (d+1) → ℝ => ∫ z, f (Fin.cons z x) ∂μ) (V d) ∧
    (∫ x, f x ∂V (d+1)) = ∫ x : Fin (d+1) → ℝ, ∫ z, f (Fin.cons z x) ∂μ ∂V d := by
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (d+2) => μ) 0).symm
  have hi := hp.integrable_comp_of_integrable hf
  have he := (hp.integral_comp' f).symm.trans (integral_prod_symm _ hi)
  have both := And.intro hi.integral_prod_right he
  simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero'] using both

theorem split_snoc {f : (Fin (d+2) → ℝ) → ℝ} (hf : Integrable f (V (d+1))) :
    Integrable (fun x : Fin (d+1) → ℝ => ∫ z, f (Fin.snoc x z) ∂μ) (V d) ∧
    (∫ x, f x ∂V (d+1)) = ∫ x : Fin (d+1) → ℝ, ∫ z, f (Fin.snoc x z) ∂μ ∂V d := by
  have hp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (d+2) => μ) (Fin.last (d+1))).symm
  have hi := hp.integrable_comp_of_integrable hf
  have he := (hp.integral_comp' f).symm.trans (integral_prod_symm _ hi)
  have both := And.intro hi.integral_prod_right he
  simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_last'] using both

theorem tail_split (hW : is_color_probability_graphon q W) (a : Fin q) (s : Fin d → Fin q) :
    Integrable (fun x : Fin (d+1) → ℝ => deg W a (x 0) * pathWt W s x) (V d) ∧
    (∫ x, pathWt W (Fin.cons a s) x ∂V (d+1)) =
      ∫ x, deg W a (x 0) * pathWt W s x ∂V d := by
  have h := split_cons (int_pathWt hW (Fin.cons a s))
  have he (x : Fin (d+1) → ℝ) : (∫ z, pathWt W (Fin.cons a s) (Fin.cons z x) ∂μ) =
      deg W a (x 0) * pathWt W s x := by
    simp_rw [pathWt_cons, integral_mul_const]
    have symm : (∫ z, W a z (x 0) ∂μ) = deg W a (x 0) :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => (hW.1 a).2 z (x 0))
    rw [symm]
  simp_rw [he] at h
  exact h

theorem int_tail (hW : is_color_probability_graphon q W) (a : Fin q) (s : Fin d → Fin q) :
    Integrable (fun x : Fin (d+1) → ℝ => deg W a (x 0) * pathWt W s x) (V d) :=
  (tail_split hW a s).1

theorem tail_integral (hW : is_color_probability_graphon q W) (a : Fin q) (s : Fin d → Fin q) :
    (∫ x, pathWt W (Fin.cons a s) x ∂V (d+1)) =
      ∫ x, deg W a (x 0) * pathWt W s x ∂V d :=
  (tail_split hW a s).2

theorem head_split (hW : is_color_probability_graphon q W) (s : Fin d → Fin q) (b : Fin q) :
    Integrable (fun x : Fin (d+1) → ℝ => pathWt W s x * deg W b (x (Fin.last d))) (V d) ∧
    (∫ x, pathWt W (Fin.snoc s b) x ∂V (d+1)) =
      ∫ x, pathWt W s x * deg W b (x (Fin.last d)) ∂V d := by
  have h := split_snoc (int_pathWt hW (Fin.snoc s b))
  simp_rw [pathWt_snoc, integral_const_mul] at h
  exact h

theorem int_head (hW : is_color_probability_graphon q W) (s : Fin d → Fin q) (b : Fin q) :
    Integrable (fun x : Fin (d+1) → ℝ => pathWt W s x * deg W b (x (Fin.last d))) (V d) :=
  (head_split hW s b).1

theorem head_integral (hW : is_color_probability_graphon q W) (s : Fin d → Fin q) (b : Fin q) :
    (∫ x, pathWt W (Fin.snoc s b) x ∂V (d+1)) =
      ∫ x, pathWt W s x * deg W b (x (Fin.last d)) ∂V d :=
  (head_split hW s b).2

theorem end_split (hW : is_color_probability_graphon q W) (a b : Fin q) (s : Fin d → Fin q) :
    Integrable (fun x : Fin (d+1) → ℝ => deg W a (x 0) * pathWt W s x * deg W b (x (Fin.last d))) (V d) ∧
    (∫ x, pathWt W (Fin.cons a (Fin.snoc s b)) x ∂V (d+2)) =
      ∫ x, deg W a (x 0) * pathWt W s x * deg W b (x (Fin.last d)) ∂V d := by
  rw [tail_integral hW]
  have h := split_snoc (int_tail hW a (Fin.snoc s b))
  simp_rw [pathWt_snoc, Fin.snoc_apply_zero, ← mul_assoc, integral_const_mul] at h
  exact h

theorem int_end (hW : is_color_probability_graphon q W) (a b : Fin q) (s : Fin d → Fin q) :
    Integrable (fun x : Fin (d+1) → ℝ => deg W a (x 0) * pathWt W s x * deg W b (x (Fin.last d))) (V d) :=
  (end_split hW a b s).1

theorem end_integral (hW : is_color_probability_graphon q W) (a b : Fin q) (s : Fin d → Fin q) :
    (∫ x, pathWt W (Fin.cons a (Fin.snoc s b)) x ∂V (d+2)) =
      ∫ x, deg W a (x 0) * pathWt W s x * deg W b (x (Fin.last d)) ∂V d :=
  (end_split hW a b s).2

end RP
end

theorem rainbow_path_integrate_ends {q d : ℕ} {W : Fin q → ℝ → ℝ → ℝ}
    (hW : is_color_probability_graphon q W) (a b : Fin q) (s : Fin d → Fin q) :
    (∫ x, RP.pathWt W (Fin.cons a (Fin.snoc s b)) x ∂(RP.V (d+2))) =
      ∫ x, RP.deg W a (x 0) * RP.pathWt W s x * RP.deg W b (x (Fin.last d)) ∂(RP.V d) := by
  exact RP.end_integral hW a b s
