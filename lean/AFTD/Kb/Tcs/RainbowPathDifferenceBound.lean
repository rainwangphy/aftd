import AFTD.Prelude
import AFTD.Kb.Tcs.RainbowPathDegreeVariance
import AFTD.Kb.Tcs.RainbowPathIntegrateEnds
import AFTD.Kb.Tcs.RainbowPathMarginalCharge
import AFTD.Kb.Tcs.RainbowPathCenteredBudget
import AFTD.Kb.Tcs.PathRainbowDensity
import AFTD.Kb.Tcs.IsDigraphon
import AFTD.Kb.Tcs.IsGraphon
import AFTD.Kb.Tcs.IsColorProbabilityGraphon

/-!
# rainbow_path_difference_bound

Topic: combinatorics   Node: a17b45f4cc00

Provenance: helper lemma. OP-4899, IN-4004. The palette question after Theorem A of arXiv:2612.51107, p. 2. Three consecutive lengths replace the active-subset expansion suggested in the initial blueprint.

Write P_d for rainbow path density on d edges, D for integrated squared degree deviation and s_d=1−d/q. For d≥1 and q>d+1, let L=P_(d+2)−2s_(d+1) P_(d+1)+s_(d+1)s_d P_d. For every t,r>0 one has 2tL ≤ D²+t²[1−P_d+2(d²+1)d(r+(1−P_2)/r)].
-/

set_option maxHeartbeats 1600000
open MeasureTheory
set_option maxHeartbeats 1300000
namespace RP
open Finset MeasureTheory
noncomputable section
variable {d q : ℕ} {W : Fin q → ℝ → ℝ → ℝ}

lemma disProd {i j : Fin (d+1)} (ij : i ≠ j) (f : ℝ → ℝ)
    (hf : Measurable f) {C : ℝ} (hb : ∀ z ∈ Set.Icc (0:ℝ) 1, |f z| ≤ C) :
    Integrable (fun x => f (x i) * f (x j)) (V d) ∧
    (∫ x, f (x i) * f (x j) ∂V d) = (∫ z, f z ∂μ)^2 := by
  have bound (s) (hs : s ∈ Set.Icc (0:ℝ) 1) (t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      |f s * f t| ≤ C * C := by
    rw [abs_mul]
    exact mul_le_mul (hb _ hs) (hb _ ht) (abs_nonneg _) ((abs_nonneg _).trans (hb _ hs))
  constructor
  · have hm : Measurable (fun x : Fin (d+1) → ℝ => f (x i) * f (x j)) :=
      (hf.comp (measurable_pi_apply i)).mul (hf.comp (measurable_pi_apply j))
    refine Integrable.of_bound hm.aestronglyMeasurable (C*C) ?_
    filter_upwards [aeV d] with x hx
    exact (Real.norm_eq_abs _).le.trans (bound _ (hx _) _ (hx _))
  rw [marg2 ij (fun s t => f s * f t)
    ((hf.comp measurable_fst).mul (hf.comp measurable_snd)) (C*C) bound]
  simp only [integral_const_mul,integral_mul_const,sq]

lemma sep_ends (hd : 0 < d) : (0 : Fin (d+1)) ≠ Fin.last d := by
  intro h
  have e : 0 = d := congrArg Fin.val h
  omega

lemma meas_dev (hW : is_color_probability_graphon q W) (i : Fin q) :
    Measurable (fun z => dev W z i) :=
  (meas_deg hW i).sub_const _

lemma dev_bound (hW : is_color_probability_graphon q W) (i : Fin q) (z)
    (hz : z ∈ Set.Icc (0:ℝ) 1) : |dev W z i| ≤ 1 := by
  obtain ⟨lo,hi⟩ := deg_mem hW i hz
  have qpos : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from Fin.pos i)
  unfold dev shift row
  exact abs_le.mpr ⟨by linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) qpos],
    le_trans (sub_le_self _ (by positivity)) hi⟩

lemma meas_energy (hW : is_color_probability_graphon q W) :
    Measurable (fun z => energy (dev W z)) :=
  Finset.measurable_sum univ (f:=fun i => fun z => (dev W z i)^2)
    (fun i _ => (meas_dev hW i).pow_const 2)

lemma en_product (hW : is_color_probability_graphon q W) (hd : 0 < d) :
    Integrable (fun x => energy (dev W (x 0)) * energy (dev W (x (Fin.last d)))) (V d) ∧
    (∫ x, energy (dev W (x 0)) * energy (dev W (x (Fin.last d))) ∂V d) = (variance W)^2 := by
  refine disProd (sep_ends hd) (fun z => energy (dev W z)) (meas_energy hW) (C:=q) ?_
  intro z hz
  rw [abs_of_nonneg (en_nn _)]
  calc
    _ ≤ ∑ _ : Fin q, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      nlinarith [(abs_le.mp (dev_bound hW i z hz)).1,(abs_le.mp (dev_bound hW i z hz)).2]
    _ = _ := by simp

lemma ip_product (hW : is_color_probability_graphon q W) (hd : 0 < d) :
    Integrable (fun x => ip (dev W (x 0)) (dev W (x (Fin.last d)))) (V d) ∧
    0 ≤ ∫ x, ip (dev W (x 0)) (dev W (x (Fin.last d))) ∂V d := by
  have eq (i) := disProd (sep_ends hd) (fun z => dev W z i) (meas_dev hW i) (dev_bound hW i)
  unfold ip
  constructor
  · exact integrable_finsetSum _ (fun i _ => (eq i).1)
  rw [integral_finsetSum _ (fun i _ => (eq i).1)]
  exact sum_nonneg fun i _ => (sq_nonneg _).trans_eq (eq i).2.symm

end
end RP
namespace RP
noncomputable section
def rate (q d : ℕ) : ℝ := 1 - (d:ℝ)/q
def diff (q : ℕ) (P : ℕ → ℝ) (d : ℕ) :=
  P (d+2) - rate q (d+1) * (P (d+1) + P (d+1)) + rate q (d+1) * rate q d * P d

end
end RP
set_option maxHeartbeats 1600000
namespace RP
open Finset MeasureTheory
noncomputable section
variable {q d : ℕ} {W : Fin q → ℝ → ℝ → ℝ}

lemma sumInt {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ}
    (p : Integrable f ν) (r : Integrable g ν) : Integrable (fun x => f x + g x) ν := p.add r

def variation (W : Fin q → ℝ → ℝ → ℝ) (x : Fin (d+1) → ℝ) :=
  remainder (edge W x) (dev W (x 0)) (dev W (x (Fin.last d)))

lemma integrate_variation (hW : is_color_probability_graphon q W) (hq : d+1 < q) :
    Integrable (variation W) (V d) ∧
    (∫ x, variation W x ∂V d) = diff q (density W) d := by
  have formula (x : Fin (d+1) → ℝ) : variation W x =
      R (Fin.cons (row W (x 0)) (Fin.snoc (edge W x) (row W (x (Fin.last d))))) -
      rate q (d+1) * (R (Fin.cons (row W (x 0)) (edge W x)) +
        R (Fin.snoc (edge W x) (row W (x (Fin.last d))))) +
      rate q (d+1) * rate q d * R (edge W x) := by
    unfold rate
    push_cast
    exact (R_centered _ _ _ hq).symm
  obtain ⟨ib,eb⟩ := rain_both d hW
  obtain ⟨il,el⟩ := rain_left d hW
  obtain ⟨ir,er⟩ := rain_right d hW
  obtain ⟨iv,ev⟩ := rain_base d hW
  have i₁ := (sumInt il ir).const_mul (rate q (d+1))
  have i₂ := iv.const_mul (rate q (d+1) * rate q d)
  rw [show (variation W : (Fin (d+1) → ℝ) → ℝ) = _ from funext formula]
  refine ⟨(ib.sub' i₁).add i₂,?_⟩
  rw [integral_add (ib.sub' i₁) i₂, integral_sub ib i₁,
    integral_const_mul,integral_add il ir,integral_const_mul,eb,el,er,ev]
  rfl

def spent (W : Fin q → ℝ → ℝ → ℝ) (x : Fin (d+1) → ℝ) :=
  ∑ i : Fin d, ∑ c, share (dev W (x 0)) c * edge W x i c

lemma spending (hW : is_color_probability_graphon q W) (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (spent W) (V d) ∧
    (∫ x, spent W x ∂V d) ≤ (d:ℝ) * (r + (1 - density W 2) / r) := by
  let a := fun (c : Fin q) (z : ℝ) => share (dev W z) c
  have hm (c) : Measurable (a c) := ((meas_dev hW c).pow_const 2).div (meas_energy hW)
  have nn : ∀ c, ∀ z ∈ Set.Icc (0:ℝ) 1, 0 ≤ a c z := fun c _ _ => share_nn _ c
  have sum : ∀ z ∈ Set.Icc (0:ℝ) 1, ∑ c, a c z ≤ 1 := fun z _ => sum_share _
  have hi (i : Fin d) := int_charge hW a hm nn sum i
  unfold spent edge
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have upper := sum_le_sum (s:=univ) (fun i (_ : i ∈ (univ : Finset (Fin d))) =>
    charge_le hW a hm nn sum i hr)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,density_two hW,
    sub_sub_cancel,a] using upper

lemma integral_estimate (hW : is_color_probability_graphon q W) (hd : 0 < d) (hq : d+1 < q)
    (t r : ℝ) (ht : 0 < t) (hr : 0 < r) :
    2*t*diff q (density W) d ≤ (variance W)^2 +
      t^2 * (1 - density W d + coef d * ((d:ℝ) * (r + (1 - density W 2)/r))) := by
  obtain ⟨iv,ev⟩ := integrate_variation hW hq
  obtain ⟨ii,ei⟩ := ip_product hW hd
  obtain ⟨ie,ee⟩ := en_product hW hd
  obtain ⟨ib,eb⟩ := rain_base d hW
  obtain ⟨is,es⟩ := spending hW d hr
  have ipen := sumInt ((integrable_const (1:ℝ)).sub' ib) (is.const_mul (coef d))
  have main : (∫ x, 2*t*(variation W x + ip (dev W (x 0)) (dev W (x (Fin.last d)))) ∂V d) ≤
      ∫ x, energy (dev W (x 0)) * energy (dev W (x (Fin.last d))) +
        t^2 * (1 - R (edge W x) + coef d * spent W x) ∂V d := by
    apply integral_mono_ae ((iv.add ii).const_mul (2*t)) (ie.add (ipen.const_mul (t^2)))
    filter_upwards [aeV d] with x hx
    exact charge_bound (edge W x) (fun i c => ((hW.1 c).1.1 _ _ (hx _) (hx _)).1)
      (fun i => hW.2 _ _ (hx _) (hx _)) (dev W (x 0)) (dev W (x (Fin.last d)))
      (shift_sum _ (by omega) (sum_deg hW (hx _))) (shift_sum _ (by omega) (sum_deg hW (hx _))) t
  rw [integral_const_mul,integral_add iv ii,ev,integral_add ie (ipen.const_mul (t^2)),
    ee,integral_const_mul,integral_add ((integrable_const _).sub' ib) (is.const_mul _),
    integral_sub (integrable_const _) ib,integral_const,probReal_univ,one_smul,eb,
    integral_const_mul] at main
  refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ei) (by positivity : 0 ≤ 2*t)).trans
    (main.trans ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left es (by unfold coef; positivity))) (sq_nonneg _))

end
end RP

theorem rainbow_path_difference_bound {q d : ℕ} {W : Fin q → ℝ → ℝ → ℝ}
    (hW : is_color_probability_graphon q W) (hd : 0 < d) (hq : d+1 < q)
    (t r : ℝ) (ht : 0 < t) (hr : 0 < r) :
    2*t*RP.diff q (RP.density W) d ≤ (RP.variance W)^2 +
      t^2 * (1 - RP.density W d + RP.coef d * ((d:ℝ) * (r + (1 - RP.density W 2)/r))) := by
  exact RP.integral_estimate hW hd hq t r ht hr
