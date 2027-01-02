import AFTD.Prelude
import AFTD.Kb.Tcs.RainbowPathIntegrateEnds
import AFTD.Kb.Tcs.RainbowPathCenteredBudget
import AFTD.Kb.Tcs.RainbowPathMarginalCharge
import AFTD.Kb.Tcs.PathRainbowDensity
import AFTD.Kb.Tcs.IsDigraphon
import AFTD.Kb.Tcs.IsGraphon
import AFTD.Kb.Tcs.IsColorProbabilityGraphon

/-!
# rainbow_path_degree_variance

Topic: combinatorics   Node: e5d02232794d

Provenance: helper lemma. OP-4899, IN-4004. The palette question after Theorem A of arXiv:2612.51107, p. 2. Exact pair loss for the path integral in equation (I.1).

For positive palette size q, rainbow path density as a function of edge count is nonincreasing, starts at one for a single edge, and equals 1−1/q minus the nonnegative integrated squared degree deviation at two edges.
-/

set_option maxHeartbeats 1600000
open MeasureTheory
noncomputable section
namespace RP

variable {m d q : ℕ} {W : Fin q → ℝ → ℝ → ℝ}

def edge (W : Fin q → ℝ → ℝ → ℝ) (x : Fin (d+1) → ℝ) (i : Fin d) (c : Fin q) : ℝ :=
  W c (x i.castSucc) (x i.succ)

def row (W : Fin q → ℝ → ℝ → ℝ) (x : ℝ) (c : Fin q) : ℝ := deg W c x

theorem wt_edge (x : Fin (d+1) → ℝ) (s : Fin d → Fin q) :
    wt (edge W x) s = pathWt W s x := rfl

theorem rain_of_wt (B : (Fin (d+1) → ℝ) → Fin m → Fin q → ℝ)
    (h : ∀ s : Fin m → Fin q, Integrable (fun x => wt (B x) s) (V d) ∧
      (∫ x, wt (B x) s ∂V d) = ∫ x, pathWt W s x ∂V m) :
    Integrable (fun x => R (B x)) (V d) ∧
    (∫ x, R (B x) ∂V d) = path_rainbow_density m q W := by
  have hi (s : emb m q) (_ : s ∈ Finset.univ) : Integrable (fun x => wt (B x) s.val) (V d) :=
    (h s.val).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold R path_rainbow_density
  rw [integral_finsetSum _ hi, cube_eq]
  exact Finset.sum_congr rfl fun s _ => (h s.val).2

theorem rain_base (d : ℕ) (hW : is_color_probability_graphon q W) :
    Integrable (fun x => R (edge W x)) (V d) ∧
    (∫ x, R (edge W x) ∂V d) = path_rainbow_density d q W :=
  rain_of_wt (edge W) (fun s => ⟨int_pathWt hW s,rfl⟩)

theorem rain_left (d : ℕ) (hW : is_color_probability_graphon q W) :
    Integrable (fun x : Fin (d+1) → ℝ => R (Fin.cons (row W (x 0)) (edge W x))) (V d) ∧
    (∫ x, R (Fin.cons (row W (x 0)) (edge W x)) ∂V d) = path_rainbow_density (d+1) q W := by
  apply rain_of_wt
  intro f
  obtain ⟨s,a,rfl⟩ : ∃ (s : Fin d → Fin q) (a : Fin q), Fin.cons a s = f :=
    ⟨Fin.tail f,f 0,Fin.cons_self_tail f⟩
  simp only [wt_cons,wt_edge,row]
  simp_rw [mul_comm (pathWt W s _)]
  exact ⟨int_tail hW a s,(tail_integral hW a s).symm⟩

theorem rain_right (d : ℕ) (hW : is_color_probability_graphon q W) :
    Integrable (fun x : Fin (d+1) → ℝ =>
      R (Fin.snoc (edge W x) (row W (x (Fin.last d))))) (V d) ∧
    (∫ x, R (Fin.snoc (edge W x) (row W (x (Fin.last d)))) ∂V d) =
      path_rainbow_density (d+1) q W := by
  apply rain_of_wt
  intro f
  obtain ⟨s,b,rfl⟩ : ∃ (s : Fin d → Fin q) (b : Fin q), Fin.snoc s b = f :=
    ⟨Fin.init f,f (Fin.last d),Fin.snoc_init_self f⟩
  simp only [wt_snoc,wt_edge,row]
  exact ⟨int_head hW s b,(head_integral hW s b).symm⟩

theorem rain_both (d : ℕ) (hW : is_color_probability_graphon q W) :
    Integrable (fun x : Fin (d+1) → ℝ =>
      R (Fin.cons (row W (x 0)) (Fin.snoc (edge W x) (row W (x (Fin.last d)))))) (V d) ∧
    (∫ x, R (Fin.cons (row W (x 0)) (Fin.snoc (edge W x) (row W (x (Fin.last d))))) ∂V d) =
      path_rainbow_density (d+2) q W := by
  apply rain_of_wt
  intro f
  obtain ⟨t,a,rfl⟩ : ∃ (t : Fin (d+1) → Fin q) (a : Fin q), Fin.cons a t = f :=
    ⟨Fin.tail f,f 0,Fin.cons_self_tail f⟩
  obtain ⟨s,b,rfl⟩ : ∃ (s : Fin d → Fin q) (b : Fin q), Fin.snoc s b = t :=
    ⟨Fin.init t,t (Fin.last d),Fin.snoc_init_self t⟩
  have e (x : Fin (d+1) → ℝ) :
      pathWt W s x * deg W b (x (Fin.last d)) * deg W a (x 0) =
      deg W a (x 0) * pathWt W s x * deg W b (x (Fin.last d)) := by ring
  simp only [wt_cons,wt_snoc,wt_edge,row,e]
  exact ⟨int_end hW a b s,(end_integral hW a b s).symm⟩

end RP
end
namespace RP
open MeasureTheory Finset
noncomputable section
variable {q : ℕ} {W : Fin q → ℝ → ℝ → ℝ}

def density (W : Fin q → ℝ → ℝ → ℝ) (m : ℕ) : ℝ := path_rainbow_density m q W

def dev (W : Fin q → ℝ → ℝ → ℝ) (z : ℝ) : Fin q → ℝ := shift (row W z)

def variance (W : Fin q → ℝ → ℝ → ℝ) : ℝ := ∫ z, energy (dev W z) ∂μ

theorem density_one (hW : is_color_probability_graphon q W) : density W 1 = 1 := by
  rw [density, ← (rain_base 1 hW).2]
  calc
    _ = ∫ _x : Fin (1+1) → ℝ, (1:ℝ) ∂V 1 := by
      apply integral_congr_ae
      filter_upwards [aeV 1] with x hx
      rw [R_one]
      exact hW.2 _ _ (hx _) (hx _)
    _ = 1 := by simp

theorem density_anti (hW : is_color_probability_graphon q W) : Antitone (density W) := by
  apply antitone_nat_of_succ_le
  intro d
  unfold density
  rw [← (rain_right d hW).2,← (rain_base d hW).2]
  apply integral_mono_ae (rain_right d hW).1 (rain_base d hW).1
  filter_upwards [aeV d] with x hx
  exact R_snoc_le (edge W x) (row W (x (Fin.last d)))
    (fun i c => ((hW.1 c).1.1 _ _ (hx i.castSucc) (hx i.succ)).1)
    (fun c => (deg_mem hW c (hx _)).1) (sum_deg hW (hx _))

theorem density_two (hW : is_color_probability_graphon q W) :
    density W 2 = 1 - ∫ z, (∑ c, (deg W c z)^2) ∂μ := by
  rw [density,← (rain_both 0 hW).2,integral_zero]
  calc
    _ = ∫ z, 1 - (∑ c, (deg W c z)^2) ∂μ := by
      apply integral_congr_ae
      filter_upwards [aeμ] with z hz
      rw [R_pair,empty_emb,sum_singleton]
      simp [pair,wt,row,sum_deg hW hz,pow_two]
    _ = _ := by
      rw [integral_sub (integrable_const _) (int_deg_sq_sum hW)]
      simp

theorem variance_nn (W : Fin q → ℝ → ℝ → ℝ) : 0 ≤ variance W :=
  integral_nonneg (fun _ => en_nn _)

theorem density_var (hW : is_color_probability_graphon q W) (hq : 0 < q) :
    density W 2 = 1 - 1/(q:ℝ) - variance W := by
  have h : variance W = (∫ z, (∑ c, (deg W c z)^2) ∂μ) - 1/(q:ℝ) := by
    unfold variance
    calc
      _ = ∫ z, (∑ c, (deg W c z)^2) - 1/(q:ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [aeμ] with z hz
        exact shift_energy (row W z) hq (sum_deg hW hz)
      _ = _ := by
        rw [integral_sub (int_deg_sq_sum hW) (integrable_const _)]
        simp
  rw [h,density_two hW]
  ring

end
end RP

theorem rainbow_path_degree_variance {q : ℕ} {W : Fin q → ℝ → ℝ → ℝ}
    (hW : is_color_probability_graphon q W) (hq : 0 < q) :
    RP.density W 1 = 1 ∧ Antitone (RP.density W) ∧ 0 ≤ RP.variance W ∧
      RP.density W 2 = 1 - 1/(q:ℝ) - RP.variance W := by
  exact ⟨RP.density_one hW, RP.density_anti hW, RP.variance_nn W, RP.density_var hW hq⟩
