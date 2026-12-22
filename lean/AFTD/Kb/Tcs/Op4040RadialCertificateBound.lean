import AFTD.Prelude
import AFTD.Kb.Tcs.DistanceRadialZonalCertificate
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583AllDegreeMoments
import AFTD.Kb.Tcs.Op3583AllDegreeExpansion
import AFTD.Kb.Tcs.Op3950ZonalBridge
import AFTD.Kb.Tcs.Op3583FisherGram
import AFTD.Kb.Tcs.UnitSubSmulPowEq
import AFTD.Kb.Tcs.ConstantDistancePotentialLinearProgrammingBound
import AFTD.Kb.Tcs.Op3583AngularAction
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient

/-!
# op4040_radial_certificate_bound

Topic: combinatorics   Node: 270f01387bf8

Provenance: helper lemma. OP-4040. IN-2547. Mixed radial midpoint route for the distance potential question related to arXiv:2612.17520 and arXiv:2612.00830. Experiments 73075, 73090, 73124 and 73151.

Under the constant distance potential hypotheses with positive radii in dimension at least two, a radial zonal certificate of degree m at least p and level D implies that N is at least D, with equal radii in case of equality.
-/

set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace ShellEnergy
open Finset

lemma compression {N n : ℕ} (A : Fin n → Fin N → ℝ) (g w : Fin N → ℝ)
    (K : Fin N → Fin N → ℝ) (P : Prop)
    (mom : P → ∀ j, ∑ i, w i*g i*(∑ l, A l i * A l j)=0)
    (neg : ∀ u : Fin N → ℝ, (P → (∑ i, u i*g i) = 0) →
      (∑ i, ∑ j, u i*u j*K i j) ≤ 0) :
    (∑ i, ∑ j, w i*w j*(K i j * (∑ l, A l i * A l j))) ≤ 0 := by
  have ann (h : P) (l : Fin n) : (∑ i, w i*A l i*g i) = 0 := by
    have z : (∑ t, (∑ i, w i*A t i*g i)^2) = 0 := by
      trans ∑ j, w j*g j*(∑ i, w i*g i*(∑ t, A t i * A t j))
      · simp_rw [sq,sum_mul_sum,mul_sum]
        rw [sum_comm (s := (univ : Finset (Fin n)))]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
        ring
      simp [mom h]
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp z l (mem_univ _))
  trans ∑ l, ∑ i, ∑ j, w i*A l i*(w j*A l j)*K i j
  · apply le_of_eq
    simp_rw [mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin n)))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s := (univ : Finset (Fin n)))]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    ring
  exact sum_nonpos fun l _ => neg (fun i => w i*A l i) (fun h => ann h l)

lemma count {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) (hw : ∀ i, 0 < w i)
    (D : ℝ) (B : Fin N → Fin N → ℝ)
    (diag : ∀ i, D * (w i)^2 ≤ B i i) (off : ∀ i j, i ≠ j → 0 ≤ B i j)
    (ub : (∑ i, ∑ j, B i j) ≤ (N:ℝ)*(∑ i, (w i)^2)) :
    D ≤ (N:ℝ) ∧ (D = (N:ℝ) → ∀ i j, i ≠ j → B i j = 0) := by
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have hW : 0 < ∑ i, (w i)^2 := sum_pos (fun i _ => pow_pos (hw i) 2) univ_nonempty
  let f (i) := ∑ j ∈ univ.erase i, B i j
  have pos (i) (j) (hj : j ∈ univ.erase i) := off i j (mem_erase.mp hj).1.symm
  have hf (i) : 0 ≤ f i := sum_nonneg (pos i)
  have low : D*(∑ i, (w i)^2) + ∑ i, f i ≤ (N:ℝ)*(∑ i, (w i)^2) := by
    rw [mul_sum,←sum_add_distrib]
    refine le_trans (sum_le_sum (fun i _ => ?_)) ub
    dsimp only [f]
    rw [sum_erase_eq_sub (mem_univ _)]
    linarith only [diag i]
  refine ⟨le_of_mul_le_mul_right ((le_add_of_nonneg_right (sum_nonneg (fun i _ => hf i))).trans low) hW,?_⟩
  intro tight i j ne
  have z : (∑ i, f i) = 0 := le_antisymm (by rw [tight] at low; linarith only [low])
    (sum_nonneg fun i _ => hf i)
  have hfi := (sum_eq_zero_iff_of_nonneg (fun k _ => hf k)).mp z i (mem_univ i)
  exact (sum_eq_zero_iff_of_nonneg (pos i)).mp hfi j (mem_erase.mpr ⟨ne.symm,mem_univ j⟩)
end ShellEnergy

open Finset in
theorem op4040_radial_certificate_bound
    {d p m N : ℕ} (hd : 2 ≤ d) (hm : p ≤ m) (hN : 0 < N)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (r : Fin N → ℝ) (hr : ∀ i, 0 < r i)
    (hc : ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, ‖u - r i • v i‖ ^ (2*p)) = C)
    (K : ℕ → Fin N → Fin N → ℝ) (D : ℝ)
    (cert : distance_radial_zonal_certificate d p m r K D) :
    D ≤ (N:ℝ) ∧ (D = (N:ℝ) → ∀ i j, r i = r j) := by
  classical
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨H,h0,ha,he⟩ := op3583_all_degree_expansion d hd' m
  obtain ⟨b,hb⟩ := op3950_zonal_bridge d m hd H ha (fun k hk => he k hk 1 le_rfl)
  let T := fun i => (r i+(r i)⁻¹)/2
  let w := fun i => (r i)^p
  let Z := fun k i j => spherical_zonal_term d k (inner ℝ (v i) (v j))
  let Y := fun k i j => w i*w j*(K k i j * Z k i j)
  let B := fun i j => ((w i)^2+(w j)^2)/2 + w i*w j*(∑ k ∈ Icc 1 m, K k i j * Z k i j)
  have ht (i) : 1 ≤ T i := by
    have hi := hr i
    unfold T
    field_simp
    nlinarith [sq_nonneg (r i-1)]
  have pw (i) : 0 < w i := pow_pos (hr i) p
  have const : ∃ L, ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ = 1 →
      (∑ i, (r i)^p * (T i - inner ℝ y (v i))^p) = L := by
    obtain ⟨C,hC⟩ := hc
    refine ⟨C / (2:ℝ)^p,fun y hy => ?_⟩
    apply (eq_div_iff (by positivity)).2
    rw [←hC y hy,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [unit_sub_smul_pow_eq _ _ _ hy (hv i) (hr i) p,mul_pow]
    unfold T
    ring
  have moments := op3583_all_degree_moments hd H h0 (fun k hk => ha k (hk.trans hm))
    (he p hm) v hv r T ht const
  have neg (k : ℕ) (hk : k ∈ Icc 1 m) : (∑ i, ∑ j, Y k i j) ≤ 0 := by
    obtain ⟨hk1,hkm⟩ := mem_Icc.mp hk
    obtain ⟨n,A,hA⟩ := (hb k hkm).2
    let g := fun i => op3583_radial_term d p (p-k) (T i)
    have z (i j) : Z k i j = ∑ l, A l (v i)*A l (v j) := hA _ _ (hv i) (hv j)
    unfold Y
    simp_rw [z]
    refine ShellEnergy.compression (fun l i => A l (v i)) g w (K k) (k ≤ p) ?_ (cert.1 k hk1 hkm)
    intro hkp j
    simp only [←z]
    have mo := moments (p-k) (by omega) _ (hv j)
    rw [show p-(p-k)=k by omega] at mo
    trans b k * (∑ i, (r i)^p * op3583_radial_term d p (p-k) (T i) * H k (inner ℝ (v j) (v i)))
    · rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      unfold w Z g
      rw [(hb k hkm).1,real_inner_comm (v i) (v j)]
      ring
    rw [mo,mul_zero]
  have diag (i) : D * (w i)^2 ≤ B i i := by
    have l := mul_le_mul_of_nonneg_right (cert.2.1 i) (sq_nonneg (w i))
    have e (k) : Z k i i = spherical_zonal_term d k 1 := by simp [Z,hv]
    unfold B
    simp_rw [e]
    linarith only [l]
  have off (i j) (ne : i ≠ j) : 0 ≤ B i j ∧ (B i j = 0 → r i = r j) := by
    exact cert.2.2 i j ne _ (by simpa [hv] using abs_real_inner_le_norm (v i) (v j))
  have ub : (∑ i, ∑ j, B i j) ≤ (N:ℝ)*(∑ i, (w i)^2) := by
    have avg : (∑ i, ∑ j, ((w i)^2+(w j)^2)/2) = (N:ℝ)*(∑ i, (w i)^2) := by
      simp_rw [←sum_div,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
      ring
    unfold B
    rw [show (∑ i, ∑ j, (((w i)^2+(w j)^2)/2 + w i*w j*(∑ k ∈ Icc 1 m, K k i j * Z k i j))) =
        (∑ i, ∑ j, ((w i)^2+(w j)^2)/2) + (∑ k ∈ Icc 1 m, ∑ i, ∑ j, Y k i j) by
          simp only [sum_add_distrib, Y,mul_sum]
          rw [sum_comm (s := Icc 1 m)]
          simp_rw [sum_comm (s := Icc 1 m) (t := (univ : Finset (Fin N)))],avg]
    exact add_le_of_nonpos_right (sum_nonpos neg)
  obtain ⟨bd,eq⟩ := ShellEnergy.count hN w pw D B diag (fun i j ne => (off i j ne).1) ub
  refine ⟨bd,fun h i j => ?_⟩
  by_cases e : i = j
  · rw [e]
  exact (off i j e).2 (eq h i j e)
