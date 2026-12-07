import AFTD.Prelude
import AFTD.Kb.Tcs.WaterFillingReservedExceptionMass
import AFTD.Kb.Tcs.WaterFillingReservedEnergySeparation
import AFTD.Kb.Tcs.WaterFillingTwoPoolWaitCertificate
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# water_filling_marked_prefix_saving

Topic: approximation   Node: 2fa5d6b4ac47

Provenance: helper lemma. Intermediate lemma for OP-2336 and the water-filling relaxation of arXiv:2611.30731, Sections 2–3.

Given the structural conclusions at a nearly tight normalized prefix, the reserved schedule saves three tenths of a squared load per machine.
-/

open Finset
open scoped BigOperators Pointwise

theorem water_filling_marked_prefix_saving {m n : ℕ} (hm : 0 < m)
    (p s : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (M : Fin n → Fin m)
    (S P G : Finset (Fin n)) (R : Finset (Fin m))
    (hS : ∀ j ∈ S, Iio j ⊆ S)
    (hPS : P ⊆ S) (hGS : G ⊆ S) (hsize : ∀ j ∈ G, 2 ≤ p j)
    (hclass : ∀ j ∈ S, j ∈ P ↔ (∑ k ∈ Iio j,p k) ≤ (m:ℝ)*p j)
    (hpmin : ∀ k ∈ P, s k = ∑ j ∈ P with j < k ∧ M j = M k, p j)
    (hRmin : ∀ k ∈ P, ∀ i ∈ R, s k ≤ ∑ j ∈ P with j < k ∧ M j = i, p j)
    (hHmin : ∀ k ∈ S \ P, ∀ i ∈ Rᶜ, s k ≤ ∑ j ∈ S \ P with j < k ∧ M j = i, p j)
    (q r T B Z Q A E : ℝ)
    (hq : (G.card:ℝ) = (m:ℝ)*q) (hr : (R.card:ℝ) = (m:ℝ)*r)
    (hT : (∑ j ∈ S,p j) = (m:ℝ)*T) (hB : (∑ j ∈ G,p j) = (m:ℝ)*B)
    (hZ : (∑ j ∈ G,(p j)^2) = (m:ℝ)*Z) (hQ : (∑ j ∈ S,(p j)^2) = (m:ℝ)*Q)
    (hE : (m:ℝ)*E = (m:ℝ)*Q+2*(∑ j ∈ S,p j*s j))
    (hr0 : 1/3 ≤ r) (hr1 : r ≤ 1/2)
    (hq0 : 28/100 ≤ q) (hq1 : q ≤ 30/100) (ht : T ≤ 7/4)
    (hwork : |T-B-1| ≤ 1/500) (hbig : |B-(1+Real.sqrt 2)*q| ≤ 1/500)
    (hsq : Q-Z ≤ 1/10^12) (hA : 1+2*B+Z-1/500 ≤ A) :
    E+3/10 ≤ A := by
  classical
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hGP : G ⊆ P := by
    intro j hj
    have hs := hGS hj
    apply (hclass j hs).2
    have hpre := sum_le_sum_of_subset_of_nonneg (f := p) (hS j hs) (fun k _ _ => hp k)
    rw [hT] at hpre
    nlinarith [mul_le_mul_of_nonneg_left (hsize j hj) hm'.le,mul_le_mul_of_nonneg_left ht hm'.le]
  let D := P \ G
  let w := (∑ j ∈ D,p j)/(m:ℝ)
  have hW : (∑ j ∈ D,p j) = (m:ℝ)*w := by dsimp [w]; field_simp
  have hcz : ∑ j ∈ D,(p j)^2 ≤ (m:ℝ)*(Q-Z) := by
    have hd := sum_sdiff hGS (f := fun j => (p j)^2)
    have hsub : D ⊆ S \ G := sdiff_subset_sdiff_left G hPS
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun j => (p j)^2) hsub (fun j _ _ => sq_nonneg _)
    linarith only [hd,hQ,hZ,hle]
  have hw0 : 0 ≤ w := div_nonneg (sum_nonneg (fun j _ => hp j)) hm'.le
  have hw1 : w ≤ 3/10000 := by
    have hx := water_filling_reserved_exception_mass p hp m (1/10000) hm'.le (by norm_num) D
      (fun j hj => (hclass j (hPS (mem_sdiff.mp hj).1)).1 (mem_sdiff.mp hj).1)
    rw [hW] at hx
    apply (le_of_mul_le_mul_left _ hm')
    nlinarith only [hx,hcz,h1,mul_le_mul_of_nonneg_left hsq hm'.le]
  have hGR : G.card < R.card := by
    exact_mod_cast (show (G.card:ℝ) < R.card by rw [hq,hr]; exact mul_lt_mul_of_pos_left (by linarith) hm')
  have hRm : R.card < m := by
    exact_mod_cast (show (R.card:ℝ) < m by rw [hr]; nlinarith [mul_lt_mul_of_pos_left (by linarith : r<1) hm'])
  have hwait := water_filling_two_pool_wait_certificate p s hp M S P G hPS hGP R hGR hRm hpmin hRmin hHmin
  change 2*(∑ j ∈ S,p j*s j) ≤ ((∑ j ∈ S,p j)-(∑ j ∈ G,p j))^2/(m-R.card:ℝ) +
      2*(∑ j ∈ G,p j)*(∑ j ∈ D,p j)/(R.card-G.card:ℝ) +
      2*(∑ j ∈ S,p j)*(∑ j ∈ D,p j)/(R.card:ℝ) at hwait
  rw [hT,hB,hq,hr,hW] at hwait
  apply water_filling_reserved_energy_separation q r T B Z Q w A E hq0 hq1 hr0 hr1 ht hwork hbig hsq hw0 hw1 hA
  apply (le_of_mul_le_mul_left _ hm')
  have eq : ((m:ℝ)*T-m*B)^2/(m-m*r) + 2*(m*B)*(m*w)/(m*r-m*q)+2*(m*T)*(m*w)/(m*r) =
      m*((T-B)^2/(1-r)+2*B*w/(r-q)+2*T*w/r) := by
    rw [show (m:ℝ)-m*r=m*(1-r) by ring,show (m:ℝ)*r-m*q=m*(r-q) by ring]
    field_simp [ne_of_gt hm',show r ≠ 0 by linarith,show 1-r ≠ 0 by linarith,show r-q ≠ 0 by linarith]
    <;> ring
  rw [eq] at hwait
  linarith only [hwait,hE]
