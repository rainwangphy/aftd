import AFTD.Prelude
import AFTD.Kb.Tcs.JeffreysRenyiSdpi
import AFTD.Kb.Tcs.QarySymmetricCriticalOrder
import AFTD.Kb.Tcs.QarySymmetricCriticalDivergenceBound
import AFTD.Kb.Tcs.QarySymmetricSdpiLowerOfBounded
import AFTD.Kb.Tcs.JeffreysRenyiDiv
import AFTD.Kb.Tcs.RenyiDiv
import AFTD.Kb.Tcs.QarySymmetricChannelApply
import AFTD.Kb.Tcs.JeffreysRenyiAdmissible
import AFTD.Kb.Tcs.Support

/-!
# qary_symmetric_jeffreys_renyi_sdpi_between_one_and_critical

Topic: information   Node: d88bc91d91fc

Provenance: helper lemma. step towards op_3413_qary_symmetric_jeffreys_renyi_critical_order

For every natural number q ≥ 3, real transition probabilities v > 0 and u > 0 with u ≠ v and v + (q - 1 : ℝ) * u = 1, and order ρ such that 1 < ρ ≤ qary_symmetric_critical_order q v u, the Jeffreys-Rényi SDPI coefficient jeffreys_renyi_sdpi q v u ρ equals (v - u)^2 / (v + u).
-/

namespace PowerLift
noncomputable section
open Finset Real

lemma one {q : ℕ} {p : ℝ} (hp : 1 < p) {x y : Fin q → ℝ}
    (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i)
    (sx : ∑ i, x i = 1) (sy : ∑ i, y i = 1) (eq : ∀ i, 0 < x i ↔ 0 < y i) :
    1 ≤ S p x y := by
  have k : ∑ i, (p*x i+(1-p)*y i) = 1 := by
    rw [sum_add_distrib,← mul_sum,← mul_sum,sx,sy]; ring
  apply k.ge.trans
  refine sum_le_sum fun i _ => ?_
  rcases (nx i).eq_or_lt with h|h
  · have e : y i = 0 := le_antisymm (not_lt.mp (mt (eq i).mpr (by linarith))) (ny i)
    simp [T,← h,e,zero_rpow (show p ≠ 0 by linarith)]
  simpa only [L,same p one_pos,div_one,one_mul] using support hp.le one_pos one_pos h ((eq i).mp h)

end
end PowerLift

theorem qary_symmetric_critical_ratio_bound
    (q : ℕ) (hq : 3 ≤ q) (v u : ℝ) (hv : 0 < v) (hu : 0 < u) (hne : u ≠ v)
    (hsum : v + (q - 1 : ℝ) * u = 1) (p : ℝ) (hp : 1 < p)
    (hc : p ≤ qary_symmetric_critical_order q v u) (x y : Fin q → ℝ)
    (hadm : jeffreys_renyi_admissible p x y) :
    jeffreys_renyi_div p (qary_symmetric_channel_apply q v u x)
      (qary_symmetric_channel_apply q v u y) / jeffreys_renyi_div p x y ≤
    (v-u)^2/(v+u) := by
  have e := qary_symmetric_critical_divergence_bound q hq v u hv hu hne hsum p hp hc x y hadm
  obtain ⟨⟨nx,sx⟩,⟨ny,sy⟩,_,h⟩ := hadm
  rw [if_neg (by linarith : ¬ p < 1)] at h
  have a := Real.log_nonneg (PowerLift.one hp nx ny sx sy h)
  have b := Real.log_nonneg (PowerLift.one hp ny nx sy sx (fun i => (h i).symm))
  have k := sub_pos.mpr hp
  have z : 0 ≤ jeffreys_renyi_div p x y :=
    add_nonneg (mul_nonneg (by positivity) a) (mul_nonneg (by positivity) b)
  rcases z.eq_or_lt with r|s
  · rw [← r,div_zero]; positivity
  exact (div_le_iff₀ s).mpr e

/-- For q ≥ 3 and 1 < ρ ≤ ρ_c, the Jeffreys-Rényi SDPI coefficient equals (v - u)^2 / (v + u). -/
theorem qary_symmetric_jeffreys_renyi_sdpi_between_one_and_critical
    (q : ℕ) (hq : 3 ≤ q) (v u : ℝ) (hv : 0 < v) (hu : 0 < u) (hne : u ≠ v)
    (hsum : v + (q - 1 : ℝ) * u = 1) (ρ : ℝ) (hρ_gt : 1 < ρ)
    (hρ_le : ρ ≤ qary_symmetric_critical_order q v u) :
    jeffreys_renyi_sdpi q v u ρ = (v - u) ^ 2 / (v + u) := by
  have bound : ∀ z ∈ PowerLift.quotients q v u ρ, z ≤ (v-u)^2/(v+u) := by
    rintro z ⟨x,y,a,rfl⟩
    exact qary_symmetric_critical_ratio_bound q hq v u hv hu hne hsum ρ hρ_gt hρ_le x y a
  have bd : BddAbove (PowerLift.quotients q v u ρ) := ⟨_,bound⟩
  have n := PowerLift.antipodal_mem hq hv hu hsum (zero_lt_one.trans hρ_gt) (ne_of_gt hρ_gt) (t:=1/2) (by norm_num) (by norm_num)
  change sSup (PowerLift.quotients q v u ρ) = _
  refine le_antisymm (csSup_le ⟨_,n⟩ bound) ?_
  have k := (PowerLift.fromBound hq hv hu hne hsum hρ_gt (fun _ hz => le_csSup bd hz)).1
  have h := add_pos hv hu
  rwa [show (v+u)*(|v-u|/(v+u))^2 = (v-u)^2/(v+u) by rw [div_pow,sq_abs]; field_simp] at k
