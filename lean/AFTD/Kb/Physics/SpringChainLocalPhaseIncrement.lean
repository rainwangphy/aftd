import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticPhaseQuantization
import AFTD.Kb.Physics.CradleQuadraticWavePhase
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Tcs.V

/-!
# spring_chain_local_phase_increment

Topic: classical_mechanics   Node: a4aab1156326

Provenance: helper lemma. OP-3551 campaign on uniform contrast for the inverse method of arXiv:2008.01685, Sections III–V. Apply the mean value theorem on each arcsine increment. Its excess over the linear increment is at most t² times the arcsine increment. Combine with the two endpoint errors in spring_chain_quadratic_phase_quantization.

For the quadratic reference chain of the phase quantization theorem with n≥10¹¹ and B≥16 take modes i≤j with frequency uⱼ≤t nB and 0≤t≤10⁻¹¹. The product of uⱼ−uᵢ with the sum of reciprocal odd-indexed b entries differs from π(j−i) by at most 10⁹(1/n+t)+4t²(j−i).
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200
namespace CradleLocal
open Real Finset CradleSegment
noncomputable section

theorem asin_diff {x y t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ t) (ht : t ≤ 1/2) :
    (y-x) ≤ arcsin y-arcsin x ∧
    arcsin y-arcsin x-(y-x) ≤ t^2*(arcsin y-arcsin x) := by
  rcases hxy.eq_or_lt with rfl|h
  · simp
  obtain ⟨z,⟨hz,hz'⟩,e⟩ := exists_hasDerivAt_eq_slope arcsin
    (fun u => 1/Real.sqrt (1-u^2)) h Real.continuous_arcsin.continuousOn
    (by intro u hu; have := hu.1; have := hu.2
        exact Real.hasDerivAt_arcsin (by linarith [hu.1]) (by linarith [hu.2]))
  have z2 : z^2 ≤ t^2 := by nlinarith
  have t2 : t^2 ≤ 1/4 := by nlinarith
  have ps : 0 < 1-z^2 := by linarith
  have hs : Real.sqrt (1-z^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hn : 0 ≤ Real.sqrt (1-z^2) := Real.sqrt_nonneg _
  have hl : 1-t^2 ≤ Real.sqrt (1-z^2) := by
    nlinarith [Real.sq_sqrt ps.le]
  have he := (div_eq_div_iff (by positivity : Real.sqrt (1-z^2) ≠ 0)
    (sub_ne_zero.mpr h.ne')).mp e
  have ho : 0 ≤ arcsin y-arcsin x := sub_nonneg.mpr (Real.monotone_arcsin h.le)
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hs ho],
    by nlinarith [mul_le_mul_of_nonneg_left hl ho]⟩

theorem accum {n : ℕ} {b : ℕ → ℝ} {B x y t : ℝ}
    (pn : 10^11 ≤ n) (pb : 16 ≤ B)
    (c : Chain (2*n) b) (g : Flat n B b)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ t*(n*B))
    (pt : 0 ≤ t) (ht : t ≤ 1/2) :
    let D := (∑ i ∈ range n, 2*arcsin (y/(2*b (2*i+1)))) -
      (∑ i ∈ range n, 2*arcsin (x/(2*b (2*i+1))))
    let L := (∑ i ∈ range n, 1/b (2*i+1))*(y-x)
    0 ≤ D-L ∧ D-L ≤ t^2*D := by
  intro D L
  have each (i) (hi : i ∈ range n) :
      let A := 2*arcsin (y/(2*b (2*i+1))) - 2*arcsin (x/(2*b (2*i+1)))
      let V := 1/b (2*i+1)*(y-x)
      0 ≤ A-V ∧ A-V ≤ t^2*A := by
    have := mem_range.mp hi
    have pp : 0 < b (2*i+1) := c.p _ (by omega) (by omega)
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have lo := (CradlePhase.range_a (by omega : 1 ≤ n) pb c g (2*i+1) (by omega) (by omega)).1
    unfold CradlePhase.a at lo
    rw [le_div_iff₀ (by positivity)] at lo
    have he : y/(2*b (2*i+1)) ≤ t := by
      rw [div_le_iff₀ (by positivity)]
      exact hy.trans (mul_le_mul_of_nonneg_left (by nlinarith) pt)
    obtain ⟨h1,h2⟩ := asin_diff (x:=x/(2*b (2*i+1))) (by positivity)
      (div_le_div_of_nonneg_right hxy (by positivity)) he ht
    intro A V
    have hv : V = 2*(y/(2*b (2*i+1))-x/(2*b (2*i+1))) := by
      unfold V
      field_simp
    unfold A
    rw [hv]
    constructor <;> linarith only [h1,h2]
  unfold D L
  rw [← sum_sub_distrib,sum_mul,← sum_sub_distrib,mul_sum]
  exact ⟨sum_nonneg (fun i hi => (each i hi).1),sum_le_sum (fun i hi => (each i hi).2)⟩

end
end CradleLocal

theorem spring_chain_local_phase_increment {n : ℕ} {B : ℝ}
    {b d : ℕ → ℝ} (pn : 10^11 ≤ n) (pb : 16 ≤ B)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b)
    (f : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (i j : Fin (n+1)) (hij : i ≤ j) (t : ℝ) (pt : 0 ≤ t) (ht : t ≤ 1/10^11)
    (low : u j ≤ t*(n*B)) :
    |(∑ l ∈ range n, 1/b (2*l+1))*(u j-u i) - Real.pi*((j.val:ℝ)-i.val)| ≤
      10^9*(1/(n:ℝ)+t)+4*t^2*((j.val:ℝ)-i.val) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have up (k) : 0 ≤ u k := by simpa only [u0] using mono.monotone (Fin.zero_le k)
  have ht' : t ≤ 1/2 := by linarith
  let D (k : Fin (n+1)) := ∑ l ∈ range n, 2*Real.arcsin (u k/(2*b (2*l+1)))
  let L := (∑ l ∈ range n, 1/b (2*l+1))*(u j-u i)
  let E := 10^8*(1/(n:ℝ)+t)
  have err (k : Fin (n+1)) (hk : k ≤ j) : |D k-Real.pi*k.val| ≤ E := by
    have h := (mono.monotone hk).trans low
    have hu : u k ≤ (n:ℝ)*B/10^11 :=
      h.trans ((mul_le_mul_of_nonneg_right ht (by positivity)).trans (by apply le_of_eq; ring))
    apply (spring_chain_quadratic_phase_quantization pn pb c g f mono u0 V k hu).trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right ((div_le_iff₀ (by positivity)).mpr h) _) (by norm_num)
  have step : 0 ≤ D j-D i-L ∧ D j-D i-L ≤ t^2*(D j-D i) :=
    CradleLocal.accum pn pb c g (up i) (mono.monotone hij) low pt ht'
  have hn : 0 ≤ E := by unfold E; positivity
  obtain ⟨l₁,u₁⟩ := abs_le.mp (err i hij)
  obtain ⟨l₂,u₂⟩ := abs_le.mp (err j le_rfl)
  have hlen : (i.val:ℝ) ≤ j.val := by exact_mod_cast hij
  have hD : D j-D i ≤ 4*((j.val:ℝ)-i.val) + 2*E := by
    linarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sub_nonneg.mpr hlen)]
  have hm := mul_le_mul_of_nonneg_left hD (sq_nonneg t)
  have hs := mul_le_mul_of_nonneg_right (show t^2 ≤ 1 by nlinarith) hn
  rw [show (10:ℝ)^9=10*10^8 by norm_num]
  rw [mul_assoc 10]
  change |L - _| ≤ 10*E+_
  exact abs_le.mpr ⟨by linarith,by linarith⟩
