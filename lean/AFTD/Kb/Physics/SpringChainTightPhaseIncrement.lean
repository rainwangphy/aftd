import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainTightPhaseQuantization
import AFTD.Kb.Physics.CradleTightWavePhase
import AFTD.Kb.Physics.SpringChainLocalPhaseIncrement
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.CradleQuadraticWavePhase
import AFTD.Kb.Tcs.V

/-!
# spring_chain_tight_phase_increment

Topic: classical_mechanics   Node: 2f33b2a4dd03

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three and the central quadratic segment.

For the tightly truncated quadratic segment of the phase quantization theorem, let i≤j with uⱼ≤tn/100 and 0≤t≤10⁻²¹. Multiplying uⱼ−uᵢ by the sum of reciprocal odd bonds gives π(j−i) up to absolute error 10¹⁹(1/n+t)+4t²(j−i).
-/

namespace CradleTightLocal
open Real Finset CradleSegment CradleLocal
noncomputable section
set_option maxHeartbeats 3200000

theorem accum {n : ℕ} {b : ℕ → ℝ} {B x y t : ℝ}
    (pn : 10^21 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : Chain (2*n) b) (g : Flat n B b)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ t*((n:ℝ)/100))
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
    have lo := (CradleTight.range_a pn pb sb c g (2*i+1) (by omega) (by omega)).1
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
end CradleTightLocal
open Finset
set_option maxHeartbeats 4200000

theorem spring_chain_tight_phase_increment {n : ℕ} {B : ℝ}
    {b d : ℕ → ℝ} (pn : 10^21 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b)
    (f : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (i j : Fin (n+1)) (hij : i ≤ j) (t : ℝ) (pt : 0 ≤ t) (ht : t ≤ 1/10^21)
    (low : u j ≤ t*((n:ℝ)/100)) :
    |(∑ l ∈ range n, 1/b (2*l+1))*(u j-u i) - Real.pi*((j.val:ℝ)-i.val)| ≤
      10^19*(1/(n:ℝ)+t)+4*t^2*((j.val:ℝ)-i.val) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have up (k) : 0 ≤ u k := by simpa only [u0] using mono.monotone (Fin.zero_le k)
  have ht' : t ≤ 1/2 := by linarith
  let D (k : Fin (n+1)) := ∑ l ∈ range n, 2*Real.arcsin (u k/(2*b (2*l+1)))
  let L := (∑ l ∈ range n, 1/b (2*l+1))*(u j-u i)
  let E := 10^18*(1/(n:ℝ)+t)
  have err (k : Fin (n+1)) (hk : k ≤ j) : |D k-Real.pi*k.val| ≤ E := by
    have h := (mono.monotone hk).trans low
    have m : u k ≤ t*n := by linarith only [h,mul_nonneg pt np.le]
    have hu : u k ≤ (n:ℝ)/10^21 := by
      linarith only [m,mul_le_mul_of_nonneg_right ht np.le]
    apply (spring_chain_tight_phase_quantization pn pb sb c g f mono u0 V k hu).trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right ((div_le_iff₀ (by positivity)).mpr m) _) (by norm_num)
  have step : 0 ≤ D j-D i-L ∧ D j-D i-L ≤ t^2*(D j-D i) :=
    CradleTightLocal.accum pn pb sb c g (up i) (mono.monotone hij) low pt ht'
  have hn : 0 ≤ E := by unfold E; positivity
  obtain ⟨l₁,u₁⟩ := abs_le.mp (err i hij)
  obtain ⟨l₂,u₂⟩ := abs_le.mp (err j le_rfl)
  have hlen : (i.val:ℝ) ≤ j.val := by exact_mod_cast hij
  have hD : D j-D i ≤ 4*((j.val:ℝ)-i.val) + 2*E := by
    linarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sub_nonneg.mpr hlen)]
  have hm := mul_le_mul_of_nonneg_left hD (sq_nonneg t)
  have hs := mul_le_mul_of_nonneg_right (show t^2 ≤ 1 by nlinarith) hn
  rw [show (10:ℝ)^19=10*10^18 by norm_num]
  rw [mul_assoc 10]
  change |L - _| ≤ 10*E+_
  exact abs_le.mpr ⟨by linarith,by linarith⟩
