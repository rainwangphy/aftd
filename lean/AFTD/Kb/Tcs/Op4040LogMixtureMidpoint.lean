import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040AlternatingMidpoint
import AFTD.Kb.Tcs.Op4040InverseProductMidpoint
import AFTD.Kb.Tcs.G

/-!
# op4040_log_mixture_midpoint

Topic: combinatorics   Node: a6f4cfb42a36

Provenance: helper lemma. OP-4040. IN-2547. Mixed midpoint approach. This step connects the all-degree radial moment polynomials to the scalar derivative test. See experiments 73124 and 73151.

With h positive and h′=((1+h)/h)^p h/(h+p) on the positive ray, let μ be any finite positive measure on the closed unit interval. The kernel obtained by evaluating exp of the integral of log(1/h+c) at arithmetic means of positive arguments has nonnegative quadratic form.
-/

set_option maxHeartbeats 3200000
set_option maxRecDepth 4000
namespace MidpointMixture
open MidpointProduct Real Finset MeasureTheory

def Class (h f : ℝ → ℝ) : Prop :=
  ∃ g, Good g ∧ ∀ x : ℝ, 0 < x → HasDerivAt f (-g (h x)) x

lemma Class.scale {h f} (hf : Class h f) (b : ℝ) (hb : 0 ≤ b) :
    Class h (fun t => b*f t) := by
  obtain ⟨g,hg,dg⟩ := hf
  exact ⟨_, (Good.const b hb).mul hg,fun x hx => by simpa only [mul_neg] using (dg x hx).const_mul b⟩

lemma Class.add {h f u} (hf : Class h f) (hu : Class h u) :
    Class h (fun t => f t+u t) := by
  obtain ⟨g,hg,dg⟩ := hf
  obtain ⟨v,hv,dv⟩ := hu
  exact ⟨_,hg.add hv,fun x hx => by simpa only [neg_add] using! (dg x hx).add (dv x hx)⟩

lemma atom (h : ℝ → ℝ) (p : ℕ) (hh : ∀ x : ℝ, 0 < x → 0 < h x)
    (dh : ∀ x : ℝ, 0 < x → HasDerivAt h (speed p (h x)) x)
    (c : ℝ) (hc : 0 ≤ c) :
    Class h (fun x => log ((h x)⁻¹+c)) := by
  have g1 : Good (fun t : ℝ => (1+t)/t) := by
    refine Good.resp ((Good.const 1 zero_le_one).add (Good.recip 0 1 le_rfl one_pos)) ?_
    intro t ht; simp; field_simp; ring
  have g2 : Good (fun t : ℝ => (t+p)⁻¹) := by
    simpa [add_comm] using Good.recip p 1 (Nat.cast_nonneg p) one_pos
  have g3 : Good (fun t : ℝ => (1+c*t)⁻¹) := by
    rcases hc.eq_or_lt with e|e
    · subst c;simpa using Good.const 1 zero_le_one
    · exact Good.recip 1 c zero_le_one e
  refine ⟨_,((g1.pow p).mul g2).mul g3,fun x hx => ?_⟩
  have ht := hh x hx
  convert! (((dh x hx).inv ht.ne').add_const c).log (show (h x)⁻¹+c ≠ 0 by positivity) using 1
  unfold speed
  simp only [Pi.inv_apply]
  field_simp
  <;> ring

lemma exp_form {p N : ℕ} (h : ℝ → ℝ) (hh : ∀ x : ℝ, 0 < x → 0 < h x)
    (dh : ∀ x : ℝ, 0 < x → HasDerivAt h (speed p (h x)) x)
    (a u : Fin N → ℝ) (ha : ∀ i, 0 < a i) (f : ℝ → ℝ) (hf : Class h f) :
    0 ≤ ∑ i, ∑ j, u i*u j * exp (f ((a i+a j)/2)) := by
  obtain ⟨g,hg,dg⟩ := hf
  let E (t) := exp (f t)
  have ed (x) (hx : 0 < x) : HasDerivAt E (E x * -g (h x)) x := (dg x hx).exp
  have it (n : ℕ) : ∃ v, Good v ∧ ∀ x : ℝ, 0 < x → seq E n x = E x * v (h x) := by
    induction n with
    | zero => exact ⟨_,Good.const 1 zero_le_one,fun x _ => by simp [seq]⟩
    | succ n ih =>
      obtain ⟨v,hv,ev⟩ := ih
      obtain ⟨r,hr,dr⟩ := hv.differential
      refine ⟨_,(hg.mul hv).add (hr.mul (speed_good p)),fun x hx => ?_⟩
      have d := (ed x hx).mul ((dr _ (hh x hx)).comp x (dh x hx))
      have de : HasDerivAt (seq E n)
          (E x * -g (h x)*v (h x) + E x * (-r (h x)*speed p (h x))) x := by
        apply d.congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds hx] with y hy using ev y hy
      change -deriv (seq E n) x = _
      rw [de.deriv];ring
  have d (n : ℕ) (x : ℝ) (hx : 0 < x) : HasDerivAt (seq E n) (-seq E (n+1) x) x := by
    obtain ⟨v,hv,ev⟩ := it n
    obtain ⟨r,hr,dr⟩ := hv.differential
    have h1 : DifferentiableAt ℝ (seq E n) x := by
      have q := (ed x hx).mul ((dr _ (hh x hx)).comp x (dh x hx))
      apply HasDerivAt.differentiableAt (q.congr_of_eventuallyEq ?_)
      filter_upwards [lt_mem_nhds hx] with y hy using ev y hy
    change HasDerivAt _ (- -deriv (seq E n) x) x
    rw [neg_neg]
    exact h1.hasDerivAt
  refine op4040_alternating_midpoint a u ha (seq E) d ?_ (Or.inl fun x _ => exp_pos _ |>.le)
  intro n x hx
  obtain ⟨v,hv,ev⟩ := it (n+1)
  rw [ev _ hx]
  exact mul_nonneg (exp_pos _).le (hv.nonneg (hh x hx))

lemma average {N : ℕ} (a u : Fin N → ℝ) (ha : ∀ i, 0 < a i)
    (h : ℝ → ℝ) (p : ℕ) (hh : ∀ x : ℝ, 0 < x → 0 < h x)
    (dh : ∀ x : ℝ, 0 < x → HasDerivAt h (speed p (h x)) x)
    (μ : Measure (Set.Icc (0:ℝ) 1)) [IsFiniteMeasure μ] [NeZero μ] :
    0 ≤ ∑ i, ∑ j, u i*u j * exp (∫ c : Set.Icc (0:ℝ) 1, log ((h ((a i+a j)/2))⁻¹ + (c:ℝ)) ∂μ) := by
  let A (ij : Fin N × Fin N) := (a ij.1 + a ij.2)/2
  let S : Set (Fin N × Fin N → ℝ) := {v | ∃ f, Class h f ∧ ∀ ij, v ij = f (A ij)}
  have cs : Convex ℝ S := by
    rintro v ⟨f,hf,ef⟩ w ⟨g,hg,eg⟩ b c hb hc _
    refine ⟨_,(hf.scale b hb).add (hg.scale c hc),fun ij => ?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ef,eg]
  let U (c : Set.Icc (0:ℝ) 1) (ij : Fin N × Fin N) := log ((h (A ij))⁻¹+(c:ℝ))
  have cu : Continuous U := by
    refine continuous_pi fun ij => ?_
    have ht := hh (A ij) (half_pos (add_pos (ha _) (ha _)))
    exact (continuous_const.add continuous_subtype_val).log (fun c =>
      (add_pos_of_pos_of_nonneg (inv_pos.mpr ht) c.property.1).ne')
  have iu : Integrable U μ := cu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : (⨍ c, U c ∂μ) ∈ closure S := by
    apply cs.closure.average_mem isClosed_closure _ iu
    exact Filter.Eventually.of_forall fun c =>
      subset_closure (show U c ∈ S from ⟨_,atom h p hh dh c c.property.1, fun _ => rfl⟩)
  let b := μ.real Set.univ
  let T : Set (Fin N × Fin N → ℝ) := {v | 0 ≤ ∑ i, ∑ j, u i*u j*exp (b*v (i,j))}
  have cl : IsClosed T := by
    exact isClosed_le continuous_const (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_apply (i,j)))))
  have sub : S ⊆ T := by
    rintro v ⟨f,hf,ef⟩
    change 0 ≤ ∑ i, ∑ j, u i*u j*exp (b*v (i,j))
    simp_rw [ef]
    exact exp_form h hh dh a u ha _ (hf.scale b measureReal_nonneg)
  have hn := closure_minimal sub cl hm
  change 0 ≤ ∑ i, ∑ j, u i*u j*exp (b*(⨍ c, U c ∂μ) (i,j)) at hn
  have e (ij : Fin N × Fin N) : b*(⨍ c, U c ∂μ) ij = ∫ c, U c ij ∂μ := by
    change (μ.real Set.univ • (⨍ c, U c ∂μ)) ij = _
    rw [measure_smul_average]
    let ev : (Fin N × Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ij
    exact (ev.integral_comp_comm iu).symm
  simp_rw [e] at hn
  exact hn
end MidpointMixture

theorem op4040_log_mixture_midpoint {p N : ℕ} (a u : Fin N → ℝ) (ha : ∀ i, 0 < a i)
    (h : ℝ → ℝ) (hh : ∀ x : ℝ, 0 < x → 0 < h x)
    (dh : ∀ x : ℝ, 0 < x → HasDerivAt h (((1+h x)/h x)^p * h x / (h x+p)) x)
    (μ : MeasureTheory.Measure (Set.Icc (0:ℝ) 1)) [MeasureTheory.IsFiniteMeasure μ] :
    0 ≤ ∑ i, ∑ j, u i*u j * Real.exp (∫ c : Set.Icc (0:ℝ) 1, Real.log ((h ((a i+a j)/2))⁻¹ + (c:ℝ)) ∂μ) := by
  by_cases e : μ = 0
  · subst μ
    simp only [MeasureTheory.integral_zero_measure,Real.exp_zero,mul_one,←Finset.mul_sum,←Finset.sum_mul]
    exact mul_self_nonneg _
  have := NeZero.mk e
  exact MidpointMixture.average a u ha h p hh dh μ
