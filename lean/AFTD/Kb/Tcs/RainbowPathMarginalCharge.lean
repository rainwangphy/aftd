import AFTD.Prelude
import AFTD.Kb.Tcs.RainbowPathIntegrateEnds
import AFTD.Kb.Tcs.IsDigraphon
import AFTD.Kb.Tcs.IsGraphon
import AFTD.Kb.Tcs.IsColorProbabilityGraphon

/-!
# rainbow_path_marginal_charge

Topic: combinatorics   Node: c58aeed2e8c1

Provenance: helper lemma. OP-4899, IN-4004. The palette question after Theorem A of arXiv:2612.51107, p. 2. This is the marginal estimate for arbitrarily uneven degree profiles.

For any edge of a path in a colour probability graphon and measurable nonnegative colour weights at the first vertex summing to at most one, the expected weight of that edge's colour is at most r plus the integrated sum of squared degrees divided by r, for every positive r.
-/

set_option maxHeartbeats 1600000
open MeasureTheory
namespace RP
open ProbabilityTheory
variable {d : ℕ} {i j k : Fin (d+1)}

theorem coordLaw (i : Fin (d+1)) :
    (V d).map (fun x => x i) = μ :=
  (measurePreserving_eval (fun _ : Fin (d+1) => μ) i).map_eq

theorem indepCoord (d : ℕ) :
    iIndepFun (fun i : Fin (d+1) => fun x : Fin (d+1) → ℝ => x i) (V d) :=
  iIndepFun_pi (μ := fun _ : Fin (d+1) => μ) (X := fun _ => id)
    (fun _ => aemeasurable_id)

theorem coordLaw₂ (hij : i ≠ j) :
    (V d).map (fun x => (x i, x j)) = μ.prod μ := by
  exact ((indepCoord d).indepFun hij |>.map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).trans
      (congrArg₂ Measure.prod (coordLaw i) (coordLaw j))

theorem coordLaw₃ (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (V d).map (fun x => (x i, x j, x k)) = μ.prod (μ.prod μ) := by
  have hi := ((indepCoord d).indepFun_prodMk (fun l => measurable_pi_apply l)
    j k i hij.symm hik.symm).symm
  exact (hi.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    ((measurable_pi_apply j).prodMk (measurable_pi_apply k)).aemeasurable).trans
      (congrArg₂ Measure.prod (coordLaw i) (coordLaw₂ hjk))

theorem marg1 (i : Fin (d+1)) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f (x i) ∂V d) = ∫ t, f t ∂μ := by
  rw [← coordLaw i]
  exact (integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable).symm

theorem marg2 (hij : i ≠ j) (f : ℝ → ℝ → ℝ)
    (hf : Measurable (fun p : ℝ × ℝ => f p.1 p.2)) (C : ℝ)
    (hb : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, |f s t| ≤ C) :
    (∫ x, f (x i) (x j) ∂V d) = ∫ s, ∫ t, f s t ∂μ ∂μ := by
  have mp : Measurable (fun x : Fin (d+1) → ℝ => (x i, x j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have h : Integrable (fun p : ℝ × ℝ => f p.1 p.2) (μ.prod μ) := by
    rw [← coordLaw₂ hij]
    refine (integrable_map_measure hf.aestronglyMeasurable mp.aemeasurable).2 ?_
    refine Integrable.of_bound (hf.comp mp).aestronglyMeasurable C ?_
    filter_upwards [aeV d] with x hx
    exact (Real.norm_eq_abs _).le.trans (hb _ (hx i) _ (hx j))
  refine Eq.trans ?_ (integral_prod _ h)
  rw [← coordLaw₂ hij]
  exact (integral_map mp.aemeasurable hf.aestronglyMeasurable).symm

theorem marg3 (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : ℝ → ℝ → ℝ → ℝ)
    (hf : Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) (C : ℝ)
    (hb : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1,
      |f s t u| ≤ C) :
    (∫ x, f (x i) (x j) (x k) ∂V d) = ∫ s, ∫ t, ∫ u, f s t u ∂μ ∂μ ∂μ := by
  have mp : Measurable (fun x : Fin (d+1) → ℝ => (x i, x j, x k)) :=
    (measurable_pi_apply i).prodMk ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
  have h : Integrable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (μ.prod (μ.prod μ)) := by
    rw [← coordLaw₃ hij hik hjk]
    refine (integrable_map_measure hf.aestronglyMeasurable mp.aemeasurable).2 ?_
    refine Integrable.of_bound (hf.comp mp).aestronglyMeasurable C ?_
    filter_upwards [aeV d] with x hx
    exact (Real.norm_eq_abs _).le.trans (hb _ (hx i) _ (hx j) _ (hx k))
  refine Eq.trans ?_ ((integral_prod _ h).trans ?_)
  · rw [← coordLaw₃ hij hik hjk]
    exact (integral_map mp.aemeasurable hf.aestronglyMeasurable).symm
  apply integral_congr_ae
  filter_upwards [h.prod_right_ae] with s hs
  exact integral_prod _ hs

end RP

namespace RP
variable {d q : ℕ} {W : Fin q → ℝ → ℝ → ℝ}

lemma charge_mem (a : Fin q → ℝ → ℝ)
    (hap : ∀ c, ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ a c x)
    (has : ∀ x ∈ Set.Icc (0:ℝ) 1, ∑ c, a c x ≤ 1)
    (c : Fin q) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : a c x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨hap c x hx, (Finset.single_le_sum (f := fun b => a b x) (fun b _ => hap b x hx)
    (Finset.mem_univ c)).trans (has x hx)⟩

lemma charge_mul_bound {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) : |u * v| ≤ 1 := by
  rw [abs_of_nonneg (mul_nonneg hu.1 hv.1)]
  exact mul_le_one₀ hu.2 hv.1 hv.2

theorem int_deg_sq_sum (hW : is_color_probability_graphon q W) :
    Integrable (fun z => ∑ c, (deg W c z)^2) μ := by
  refine integrable_finsetSum _ (fun c _ => ?_)
  refine Integrable.of_bound ((meas_deg hW c).pow_const 2).aestronglyMeasurable 1 ?_
  filter_upwards [aeμ] with z hz
  rw [Real.norm_eq_abs, sq]
  exact charge_mul_bound (deg_mem hW c hz) (deg_mem hW c hz)

lemma int_charge_term (hW : is_color_probability_graphon q W) (a : Fin q → ℝ → ℝ)
    (ha : ∀ c, Measurable (a c)) (hap : ∀ c, ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ a c x)
    (has : ∀ x ∈ Set.Icc (0:ℝ) 1, ∑ c, a c x ≤ 1) (i : Fin d) (c : Fin q) :
    Integrable (fun x => a c (x 0) * W c (x i.castSucc) (x i.succ)) (V d) := by
  have hp : Measurable (fun x : Fin (d+1) → ℝ => (x i.castSucc, x i.succ)) :=
    (measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ)
  have hw := (hW.1 c).1.2.comp hp
  have hm : Measurable (fun x : Fin (d+1) → ℝ => a c (x 0) * W c (x i.castSucc) (x i.succ)) :=
    ((ha c).comp (measurable_pi_apply 0)).mul
      hw
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [aeV d] with x hx
  rw [Real.norm_eq_abs]
  exact charge_mul_bound (charge_mem a hap has c (hx _)) ((hW.1 c).1.1 _ _ (hx _) (hx _))

theorem int_charge (hW : is_color_probability_graphon q W) (a : Fin q → ℝ → ℝ)
    (ha : ∀ c, Measurable (a c)) (hap : ∀ c, ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ a c x)
    (has : ∀ x ∈ Set.Icc (0:ℝ) 1, ∑ c, a c x ≤ 1) (i : Fin d) :
    Integrable (fun x => ∑ c, a c (x 0) * W c (x i.castSucc) (x i.succ)) (V d) :=
  integrable_finsetSum _ (fun c _ => int_charge_term hW a ha hap has i c)

lemma int_charge_deg_term (hW : is_color_probability_graphon q W) (a : Fin q → ℝ → ℝ)
    (ha : ∀ c, Measurable (a c)) (hap : ∀ c, ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ a c x)
    (has : ∀ x ∈ Set.Icc (0:ℝ) 1, ∑ c, a c x ≤ 1) (i : Fin d) (c : Fin q) :
    Integrable (fun x => a c (x 0) * deg W c (x i.castSucc)) (V d) := by
  have hm : Measurable (fun x : Fin (d+1) → ℝ => a c (x 0) * deg W c (x i.castSucc)) :=
    ((ha c).comp (measurable_pi_apply 0)).mul ((meas_deg hW c).comp (measurable_pi_apply i.castSucc))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [aeV d] with x hx
  rw [Real.norm_eq_abs]
  exact charge_mul_bound (charge_mem a hap has c (hx _)) (deg_mem hW c (hx _))

lemma charge_term_eq (hW : is_color_probability_graphon q W) (a : Fin q → ℝ → ℝ)
    (ha : ∀ c, Measurable (a c)) (hap : ∀ c, ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ a c x)
    (has : ∀ x ∈ Set.Icc (0:ℝ) 1, ∑ c, a c x ≤ 1) (i : Fin d) (c : Fin q) :
    (∫ x, a c (x 0) * W c (x i.castSucc) (x i.succ) ∂V d) =
      ∫ x, a c (x 0) * deg W c (x i.castSucc) ∂V d := by
  have h0 : (0 : Fin (d+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  by_cases e : (0 : Fin (d+1)) = i.castSucc
  · rw [← e]
    refine (marg2 h0 (fun s t => a c s * W c s t)
      (((ha c).comp measurable_fst).mul (hW.1 c).1.2) 1
      (fun s hs t ht => charge_mul_bound (charge_mem a hap has c hs)
        ((hW.1 c).1.1 s t hs ht))).trans ?_
    rw [marg1 0 (fun s => a c s * deg W c s) ((ha c).mul (meas_deg hW c))]
    simp only [integral_const_mul, deg]
  have hcs : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  refine (marg3 e h0 hcs (fun s t u => a c s * W c t u)
    (((ha c).comp measurable_fst).mul ((hW.1 c).1.2.comp measurable_snd)) 1
    (fun s hs t ht u hu => charge_mul_bound (charge_mem a hap has c hs)
      ((hW.1 c).1.1 t u ht hu))).trans ?_
  rw [marg2 e (fun s t => a c s * deg W c t)
    (((ha c).comp measurable_fst).mul ((meas_deg hW c).comp measurable_snd)) 1
    (fun s hs t ht => charge_mul_bound (charge_mem a hap has c hs) (deg_mem hW c ht))]
  simp only [integral_const_mul, deg]

lemma charge_scalar {r u v : ℝ} (hr : 0 < r) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    u * v ≤ r * u + v^2 / r := by
  rcases le_total v r with h|h
  · exact (mul_le_mul_of_nonneg_left h hu.1).trans
      ((mul_comm _ _).le.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hr.le)))
  have hv : 0 ≤ v := hr.le.trans h
  refine (mul_le_of_le_one_left hv hu.2).trans ?_
  refine le_add_of_nonneg_of_le (mul_nonneg hr.le hu.1) ((le_div_iff₀ hr).2 ?_)
  rw [sq]
  exact mul_le_mul_of_nonneg_left h hv

theorem charge_le (hW : is_color_probability_graphon q W) (a : Fin q → ℝ → ℝ)
    (ha : ∀ c, Measurable (a c)) (hap : ∀ c, ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ a c x)
    (has : ∀ x ∈ Set.Icc (0:ℝ) 1, ∑ c, a c x ≤ 1) (i : Fin d) {r : ℝ} (hr : 0 < r) :
    (∫ x, (∑ c, a c (x 0) * W c (x i.castSucc) (x i.succ)) ∂V d) ≤
      r + (∫ z, (∑ c, (deg W c z)^2) ∂μ) / r := by
  have he : (∫ x, (∑ c, a c (x 0) * W c (x i.castSucc) (x i.succ)) ∂V d) =
      (∫ x, (∑ c, a c (x 0) * deg W c (x i.castSucc)) ∂V d) := by
    rw [integral_finsetSum _ (fun c _ => int_charge_term hW a ha hap has i c),
      integral_finsetSum _ (fun c _ => int_charge_deg_term hW a ha hap has i c)]
    exact Finset.sum_congr rfl fun c _ => charge_term_eq hW a ha hap has i c
  rw [he]
  have hp : MeasurePreserving (fun x : Fin (d+1) → ℝ => x i.castSucc) (V d) μ :=
    measurePreserving_eval (fun _ : Fin (d+1) => μ) i.castSucc
  have hI : Integrable (fun x => ∑ c, (deg W c (x i.castSucc))^2) (V d) :=
    hp.integrable_comp_of_integrable (int_deg_sq_sum hW)
  have hm : Measurable (fun z => ∑ c, (deg W c z)^2) :=
    Finset.measurable_sum Finset.univ (f := fun c => fun z => (deg W c z)^2)
      fun c _ => (meas_deg hW c).pow_const 2
  calc
    _ ≤ ∫ x, r + (∑ c, (deg W c (x i.castSucc))^2) / r ∂V d := by
      refine integral_mono_ae (integrable_finsetSum _
        (fun c _ => int_charge_deg_term hW a ha hap has i c))
        ((integrable_const _).add (hI.div_const r)) ?_
      filter_upwards [aeV d] with x hx
      refine (Finset.sum_le_sum (s := Finset.univ) (fun c _ =>
        charge_scalar (v := deg W c (x i.castSucc)) hr (charge_mem a hap has c (hx 0)))).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      exact add_le_add_left (mul_le_of_le_one_right hr.le (has _ (hx _))) _
    _ = _ := by
      rw [integral_add (integrable_const _) (hI.div_const r), integral_div,
        marg1 i.castSucc _ hm, integral_const, probReal_univ, one_smul]

end RP

theorem rainbow_path_marginal_charge {q d : ℕ} {W : Fin q → ℝ → ℝ → ℝ}
    (hW : is_color_probability_graphon q W) (a : Fin q → ℝ → ℝ)
    (ha : ∀ c, Measurable (a c)) (hap : ∀ c, ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ a c x)
    (has : ∀ x ∈ Set.Icc (0:ℝ) 1, ∑ c, a c x ≤ 1) (i : Fin d) {r : ℝ} (hr : 0 < r) :
    (∫ x, (∑ c, a c (x 0) * W c (x i.castSucc) (x i.succ)) ∂(RP.V d)) ≤
      r + (∫ z, (∑ c, (RP.deg W c z)^2) ∂(RP.μ)) / r := by
  exact RP.charge_le hW a ha hap has i hr
