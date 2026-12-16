import AFTD.Prelude
import AFTD.Kb.Physics.CradleLocalPhaseTracking
import AFTD.Kb.Physics.CradleArcsineSlopeControl

/-!
# cradle_arcsine_interval_bounds

Topic: classical_mechanics   Node: 463aeef6e7fc

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Apply the interval mean value theorem to the phase of each prefix and use the quadratic slope bounds, retaining the prefix length factor. Estimate the complementary sum termwise.

For 1/4≤aⱼ≤1 write Pᵢ(x)=∑_{j<i}2 arcsin(aⱼx), Dᵢ=∑_{j<i}2aⱼ. Then 0≤Dᵢ≤Dₙ−(n−i)/2 and 5Dᵢ≤4Dₙ if 2i≤n. For x,y in [0,t] with t≤1/2, |Pᵢ(y)−Pᵢ(x)−Dᵢ(y−x)|≤2Dᵢt²|y−x| and Dᵢ|y−x|≤|Pᵢ(y)−Pᵢ(x)|.
-/

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 2500

theorem cradle_arcsine_interval_bounds {n : ℕ} (a : ℕ → ℝ)
    (ha : ∀ j < n, 1/4 ≤ a j ∧ a j ≤ 1) :
    let P := fun (i : ℕ) (x : ℝ) => ∑ j ∈ Finset.range i, 2*Real.arcsin (a j*x)
    let D := fun i => ∑ j ∈ Finset.range i, 2*a j
    ∀ i ≤ n, 0 ≤ D i ∧ D i + ((n:ℝ)-i)/2 ≤ D n ∧ (2*i ≤ n → 5*D i ≤ 4*D n) ∧
      ∀ t x y : ℝ, t ≤ 1/2 → 0 ≤ x → x ≤ t → 0 ≤ y → y ≤ t →
        |P i y-P i x-D i*(y-x)| ≤ D i*(2*t^2)*|y-x| ∧
        D i*|y-x| ≤ |P i y-P i x| := by
  intro P D i hi
  have ci := cradle_arcsine_slope_control a ha i hi
  have e : CradleSlope.slope a i 0 = D i := CradleSlope.zero a i
  have di : (i:ℝ)/2 ≤ D i := ci.1.trans e.le
  have pi : 0 ≤ D i := (by positivity : (0:ℝ) ≤ i/2).trans di
  have tail : D i + ((n:ℝ)-i)/2 ≤ D n := by
    have h := sum_le_sum (s:=range (n-i)) (f:=fun _ => (1:ℝ)/2)
      (g:=fun j => 2*a (i+j)) (fun j hj => by
        have := mem_range.mp hj
        linarith [(ha (i+j) (by omega)).1])
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hi] at h
    have eq := sum_range_add (fun j => 2*a j) i (n-i)
    rw [Nat.add_sub_of_le hi] at eq
    unfold D
    linarith
  refine ⟨pi,tail,?_,?_⟩
  · intro h
    have h' : 2*(i:ℝ) ≤ n := by exact_mod_cast h
    linarith [e.ge.trans ci.2.1]
  intro t x y st px sx py sy
  have df (z : ℝ) (hz : z ∈ Set.Icc 0 t) :
      HasDerivAt (P i) (CradleSlope.slope a i z) z :=
    (ci.2.2 z hz.1 (hz.2.trans st)).1
  obtain ⟨z,hz,_,eq⟩ := CradleTrack.mv py sy df x ⟨px,sx⟩
  let u := CradleSlope.slope a i z
  have lb : D i*(z^2/32) ≤ u-D i := by rw [←e];exact (ci.2.2 z hz.1 (hz.2.trans st)).2.1
  have ub : u-D i ≤ D i*(2*z^2) := by rw [←e];exact (ci.2.2 z hz.1 (hz.2.trans st)).2.2.1
  have pos : 0 ≤ u-D i := (by positivity : 0 ≤ D i*(z^2/32)).trans lb
  change P i y-P i x = u*(y-x) at eq
  rw [eq,←sub_mul,abs_mul,abs_of_nonneg pos,abs_mul,abs_of_nonneg (by linarith : 0 ≤ u)]
  have ts : z^2 ≤ t^2 := pow_le_pow_left₀ hz.1 hz.2 2
  exact ⟨mul_le_mul_of_nonneg_right (ub.trans (by gcongr)) (abs_nonneg _),
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)⟩
