import AFTD.Prelude
import AFTD.Kb.Physics.CradleCardinalSquareSum
import AFTD.Kb.Physics.CradleRepairedWaveFit
import AFTD.Kb.Physics.CradleReflectedWaveFit
import AFTD.Kb.Physics.CradleTrigonometricCardinalDecay
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cradle_repaired_subset_energy

Topic: classical_mechanics   Node: 83d6965c602d

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Bound the coefficient square sum by the cardinal decay. Apply the perturbed Fourier norm bound and select a maximal sample in each cell. Bound the sparse repairs by finite Cauchy–Schwarz, using K≤√L.

Put K=2M+1. Let |bⱼ−j|≤e≤10⁻⁸ and (1+|j|)³cⱼ⁴≤δ⁴ on |j|≤M. On a set of L≥K² indices suppose d is in [−1/2,1/2) with half-open interval count errors at most 1000√L. Let v be arbitrary and equal to d except for at most 4004√L indices. The sum over these indices of the squared modulus of ∑ cⱼ exp(2πibⱼv) is at most 10⁹δ²L. The bound also applies after setting any subset of coefficients to zero.
-/

open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 3200

namespace CradleSubset
open CradleFit CradleCard
open scoped ComplexConjugate

lemma fit {M : ℕ} {e : ℝ} {b t : ℤ → ℝ}
    (h : Info M e b) (ht : ∀ k ∈ J M, |K M*t k-(k:ℝ)| ≤ 1/2) (c : ℤ → ℂ) :
    (∑ k ∈ J M, ‖∑ j ∈ J M, c j*E (b j*t k)‖^2) ≤
      30000*K M*(∑ j ∈ J M, ‖c j‖^2) := by
  have p := kp M
  have hb (j : ℤ) (hj : j ∈ J M) : ‖col M b j‖≤1 := by
    unfold col
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos p,
      abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ p,K]
    linarith [range_b h hj,modest hj]
  have hm : ∑ j ∈ J M, ‖c j*col M b j‖^2 ≤ ∑ j ∈ J M, ‖c j‖^2 := by
    refine sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb j hj)
  have H (k : ℤ) (_ : k ∈ J M) :
      ‖∑ j ∈ J M, c j*E (b j*t k)‖^2 ≤
      2*‖∑ j ∈ J M, c j*old M b k j‖^2+
      2*‖∑ j ∈ J M, c j*(E (b j*t k)-old M b k j)‖^2 := by
    apply le_trans _ twice
    simp only [mul_sub,sum_sub_distrib,add_sub_cancel]
    exact le_rfl
  have H' := sum_le_sum H
  rw [sum_add_distrib,←mul_sum,←mul_sum] at H'
  linarith only [H',old_bound h c,move h ht c,mul_le_mul_of_nonneg_left hm p.le,
    mul_nonneg p.le (show 0 ≤ ∑ j ∈ J M, ‖c j‖^2 from sum_nonneg fun _ _ => sq_nonneg _)]

end CradleSubset
open CradleFit CradleCard

theorem cradle_repaired_subset_energy {M : ℕ} {e δ : ℝ}
    (pe : 0 ≤ e) (se : e ≤ 1/10^8) (b c : ℤ → ℝ)
    (sb : ∀ j ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |b j-(j:ℝ)| ≤ e)
    (hc : ∀ j ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), (1+|(j:ℝ)|)^3*(c j)^4 ≤ δ^4)
    (S : Finset ℕ) (d v : ℕ → ℝ) :
    let K := 2*(M:ℝ)+1
    let J := Finset.Icc (-(M:ℤ)) (M:ℤ)
    let E := fun x : ℝ => Complex.exp (↑(2*Real.pi*x)*Complex.I)
    let L := (S.card:ℝ)
    K^2 ≤ L → (∀ k ∈ S, -1/2 ≤ d k ∧ d k < 1/2) →
    ((S.filter (fun k => v k ≠ d k)).card:ℝ) ≤ 4004*Real.sqrt L →
    (∀ x y : ℝ, -1/2 ≤ x → x ≤ y → y ≤ 1/2 →
      |((S.filter (fun k => x ≤ d k ∧ d k < y)).card:ℝ) - (y-x)*L| ≤ 1000*Real.sqrt L) →
    (∑ k ∈ S, ‖∑ j ∈ J, (c j:ℂ)*E (b j*v k)‖^2) ≤ 10^9*δ^2*L := by
  intro K J E L hl hd he hcnt
  have pk : 0 < K := by unfold K; positivity
  have pl : 0 < L := lt_of_lt_of_le (by positivity) hl
  have le : Real.sqrt L ≤ L/K := by
    rw [le_div_iff₀ pk]
    exact (mul_le_mul_of_nonneg_left ((Real.le_sqrt pk.le pl.le).mpr hl)
      (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt pl.le).le
  let u := fun j => (c j:ℂ)
  let p := fun t : ℝ => ‖∑ j ∈ J, u j*E (b j*t)‖^2
  have hp (t : ℝ) : 0 ≤ p t := sq_nonneg _
  have cnt (x y : ℝ) (hx : -1/2 ≤ x) (hy : x ≤ y) (hy' : y ≤ 1/2) (eq : y-x = 1/K) :
      ((S.filter (fun k => x ≤ d k ∧ d k < y)).card:ℝ) ≤ 1001*(L/K) := by
    have h := (abs_le.mp (hcnt x y hx hy hy')).2
    rw [eq,one_div,inv_mul_eq_div] at h
    linarith
  have sq : ∑ j ∈ J, ‖u j‖^2 ≤ 5*δ^2 := by
    simp only [u,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact cradle_cardinal_square_sum (M:=M) c hc
  have lim (t : ℤ → ℝ) (ht : ∀ k ∈ J, |K*t k-(k:ℝ)| ≤ 1/2) :
      ∑ k ∈ J, p (t k) ≤ 30000*K*(5*δ^2) := by
    have h : CradleCard.Info M e b := ⟨pe,se,sb⟩
    exact (CradleSubset.fit h ht u).trans (mul_le_mul_of_nonneg_left sq (by positivity))
  have hsum : ∑ k ∈ S, p (d k) ≤ 1001*(L/K)*(30000*K*(5*δ^2)) :=
    CradleSample.sample (M:=M) S d hd _ (by positivity) cnt p hp _ lim
  have single (t : ℝ) : p t ≤ K*(5*δ^2) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    have un (j) : ‖u j*E (b j*t)‖ = ‖u j‖ := by rw [norm_mul,show ‖E (b j*t)‖=1 from en _,mul_one]
    simp only [un]
    have aux := sq_sum_le_card_mul_sum_sq (s:=J) (f:=fun j => ‖u j‖)
    have cj : (J.card:ℝ)=K := by
      change ((CradleFit.J M).card:ℝ)=_
      rw [cardJ];push_cast;rfl
    rw [cj] at aux
    exact aux.trans (mul_le_mul_of_nonneg_left sq pk.le)
  have hstep (k : ℕ) (_ : k ∈ S) :
      p (v k) ≤ p (d k) + (if v k ≠ d k then (1:ℝ) else 0)*(K*(5*δ^2)) := by
    by_cases h : v k = d k
    · simp [h]
    rw [if_pos h,one_mul]
    exact (single _).trans (le_add_of_nonneg_left (hp _))
  apply le_trans (sum_le_sum hstep)
  rw [sum_add_distrib,←sum_mul,sum_boole]
  apply le_trans (add_le_add hsum (mul_le_mul_of_nonneg_right (he.trans
    (mul_le_mul_of_nonneg_left le (by norm_num))) (by positivity)))
  field_simp
  linarith only [sq_nonneg δ]
