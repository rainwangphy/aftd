import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFourRegularRivalsQueryBound
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals

/-!
# cake_four_continuous_density_query_bound

Topic: fair_division   Node: f380de52930b

Provenance: original. Related work: OP-4191, IN-2741, session 10 (December 26). A case of cake_four_one_pair_query_bound. See state/campaigns/bounded_envy_free_two_intervals/session10b.md.

Let M>0 be a real number and let omega be a real function with omega(s) tending to 0 as s tends to 0 through nonnegative values. There are a natural number T and one deterministic four-agent cake protocol p, using at most T queries on every path, with the following property. Let mu be any cake profile of four atomless probability measures on [0,1], agents numbered from 0, such that agents 2 and 3 have the same measure nu, and such that for each agent i in {0,1} there is a real function f for which
(1) mu_i has density max(f,0) with respect to nu;
(2) 1/M <= f(x) <= M for every x in [0,1];
(3) |f(y)-f(x)| <= omega(nu[x,y]) for all 0<=x<=y<=1.
Then every legal run of p on mu ends in a complete envy-free division in which each agent receives at most two intervals. The function f may depend on the profile and on i. The bound T depends only on M and omega.
-/

namespace CakeContinuous
open MeasureTheory Set Filter Topology
noncomputable section

lemma squeeze {ν μ : Measure ℝ} [IsFiniteMeasure ν] {f : ℝ → ℝ}
    (e : μ = ν.withDensity (fun x => ENNReal.ofReal (f x))) {x y l h : ℝ} (l0 : 0 ≤ l) (h0 : 0 ≤ h)
    (b : ∀ t ∈ Icc x y, l ≤ f t ∧ f t ≤ h) :
    l*ν.real (Icc x y) ≤ μ.real (Icc x y) ∧ μ.real (Icc x y) ≤ h*ν.real (Icc x y) := by
  have E : μ (Icc x y) = ∫⁻ t in Icc x y, ENNReal.ofReal (f t) ∂ν := by
    rw [e,withDensity_apply _ measurableSet_Icc]
  have up : μ (Icc x y) ≤ ENNReal.ofReal h * ν (Icc x y) := by
    rw [E,←setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal (b t ht).2
  have dn : ENNReal.ofReal l * ν (Icc x y) ≤ μ (Icc x y) := by
    rw [E,←setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal (b t ht).1
  have top : ENNReal.ofReal h * ν (Icc x y) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  constructor
  · have := ENNReal.toReal_mono (ne_top_of_le_ne_top top up) dn
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal l0] at this
  have := ENNReal.toReal_mono top up
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal h0] at this

lemma inside {ν μ : Measure ℝ} [IsFiniteMeasure ν] {f : ℝ → ℝ} {N : ℝ} (N1 : 1 ≤ N) {a b x y u v ε : ℝ}
    (e : μ = ν.withDensity (fun x => ENNReal.ofReal (f x)))
    (he : ε = 1/(N*(2000*N^2+1))) (fa : 1/N ≤ f a)
    (c : ∀ t ∈ Icc a b, |f t - f a| ≤ ε)
    (ax : a ≤ x) (yb : y ≤ b) (au : a ≤ u) (vb : v ≤ b) :
    1000*N^2*(μ.real (Icc x y)*ν.real (Icc u v)) ≤ (1000*N^2+1)*(μ.real (Icc u v)*ν.real (Icc x y)) := by
  have N0 : 0 < N := by linarith
  have e0 : 0 < ε := by rw [he]; positivity
  have key : (2000*N^2+1)*ε = 1/N := by rw [he]; field_simp
  have le : ε ≤ f a := by
    refine le_trans ?_ fa
    rw [←key]
    have : 0 ≤ 2000*N^2*ε := by positivity
    linarith
  have r (t) (ht : t ∈ Icc a b) : f a - ε ≤ f t ∧ f t ≤ f a + ε := by
    have := abs_le.mp (c t ht); constructor <;> linarith [this.1,this.2]
  have X := (squeeze e (l := f a-ε) (h := f a+ε) (x:=x) (y:=y) (by linarith) (by linarith)
    fun t ht => r t ⟨ax.trans ht.1,ht.2.trans yb⟩).2
  have V := (squeeze e (l := f a-ε) (h := f a+ε) (x:=u) (y:=v) (by linarith) (by linarith)
    fun t ht => r t ⟨au.trans ht.1,ht.2.trans vb⟩).1
  obtain ⟨p,hp⟩ : ∃ p, p = ν.real (Icc x y) := ⟨_,rfl⟩
  obtain ⟨q,hq⟩ : ∃ q, q = ν.real (Icc u v) := ⟨_,rfl⟩
  have p0 : 0 ≤ p := by rw [hp]; exact measureReal_nonneg
  have q0 : 0 ≤ q := by rw [hq]; exact measureReal_nonneg
  rw [←hp] at X ⊢
  rw [←hq] at V ⊢
  have A := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right X q0) (by positivity : 0 ≤ 1000*N^2)
  have B := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right V p0) (by positivity : 0 ≤ 1000*N^2+1)
  have C : 0 ≤ (f a - (2000*N^2+1)*ε)*(p*q) := mul_nonneg (by rw [key]; linarith) (mul_nonneg p0 q0)
  refine A.trans (le_trans ?_ B)
  linarith
end
end CakeContinuous

theorem cake_four_continuous_density_query_bound (M : ℝ) (hM : 0 < M) (ω : ℝ → ℝ)
    (hω : Filter.Tendsto ω (nhdsWithin 0 (Set.Ici 0)) (nhds 0)) :
    ∃ (T : ℕ) (p : RwCakeProtocol 4), rw_cake_queries_le T p ∧
      ∀ μ : Fin 4 → MeasureTheory.Measure ℝ, is_cake_profile μ → μ 2 = μ 3 →
        (∀ i, i = 0 ∨ i = 1 → ∃ f : ℝ → ℝ,
          μ i = (μ 2).withDensity (fun x => ENNReal.ofReal (f x)) ∧
          (∀ x ∈ Set.Icc (0:ℝ) 1, 1/M ≤ f x ∧ f x ≤ M) ∧
          ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ ω ((μ 2).real (Set.Icc x y))) →
        rw_cake_envy_free_intervals 2 μ p := by
  obtain ⟨n,hn⟩ := exists_nat_ge (max M 1)
  have nM : M ≤ (n:ℝ) := (le_max_left _ _).trans hn
  have n1 : 1 ≤ (n:ℝ) := (le_max_right _ _).trans hn
  have n0 : (0:ℝ) < n := by linarith
  obtain ⟨ε,he⟩ : ∃ ε : ℝ, ε = 1/((n:ℝ)*(2000*(n:ℝ)^2+1)) := ⟨_,rfl⟩
  have e0 : 0 < ε := by rw [he]; positivity
  obtain ⟨δ,d0,hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hω ε e0
  obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
  have m0' : (0:ℝ) < m := (by positivity : 0 < 1/δ).trans hm
  have m0 : 0 < m := by exact_mod_cast m0'
  obtain ⟨T,p,hp,h⟩ := cake_four_regular_rivals_query_bound n m m0
  refine ⟨T,p,hp,fun μ hμ tw dens => h μ hμ tw ?_ ?_⟩
  · intro i hi x y x0 xy y1
    obtain ⟨f,e,b,-⟩ := dens i hi
    haveI := (hμ 2).1
    have s := CakeContinuous.squeeze e (l := 1/M) (h := M) (x:=x) (y:=y) (by positivity) hM.le
      fun t ht => b t ⟨x0.trans ht.1,ht.2.trans y1⟩
    have a0 : 0 ≤ (μ 2).real (Set.Icc x y) := MeasureTheory.measureReal_nonneg
    have c0 : 0 ≤ (μ i).real (Set.Icc x y) := MeasureTheory.measureReal_nonneg
    constructor
    · have := s.1
      rw [one_div,inv_mul_le_iff₀ hM] at this
      exact this.trans (mul_le_mul_of_nonneg_right nM c0)
    exact s.2.trans (mul_le_mul_of_nonneg_right nM a0)
  intro i hi a b x y u v a0 b1 sm ax xy yb au uv vb
  obtain ⟨f,e,bd,cont⟩ := dens i hi
  haveI := (hμ 2).1
  have ab := (ax.trans xy).trans yb
  refine CakeContinuous.inside n1 e he ?_ ?_ ax yb au vb
  · refine le_trans ?_ (bd a ⟨a0,ab.trans b1⟩).1
    exact one_div_le_one_div_of_le hM nM
  intro t ht
  refine (cont a t a0 ht.1 (ht.2.trans b1)).trans ?_
  have s0 : 0 ≤ (μ 2).real (Set.Icc a t) := MeasureTheory.measureReal_nonneg
  have sl : (μ 2).real (Set.Icc a t) ≤ (μ 2).real (Set.Icc a b) :=
    MeasureTheory.measureReal_mono (Set.Icc_subset_Icc_right ht.2)
  have lt : (μ 2).real (Set.Icc a t) < δ := by
    have w : (μ 2).real (Set.Icc a b) ≤ 1/m := by rw [le_div_iff₀ m0']; linarith
    have : 1/(m:ℝ) < δ := by rw [div_lt_iff₀ m0']; rw [div_lt_iff₀ d0] at hm; linarith
    linarith
  have := hd (Set.mem_Ici.mpr s0) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg s0]; exact lt)
  rw [Real.dist_eq,sub_zero] at this
  exact (le_abs_self _).trans this.le
