import AFTD.Prelude
import AFTD.Kb.Tcs.ForestRealStable
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# forest_diagonal_curvature

Topic: combinatorics   Node: b4f946d16dfd

Provenance: helper lemma. Helper for the obstruction in OP-3677, arXiv:2612.21051, Sections 5, 6 and 8. Every complex root of the diagonal polynomial is real by stability and conjugation, apart from the zero polynomial case. The inequality holds on linear factors and is preserved by multiplication.

If a real bivariate polynomial p is stable and q(t)=p(t−1,t−1), then q(0)q″(0)≤q′(0)².
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

noncomputable def forest_diagonal_line : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] Polynomial ℝ :=
  (MvPolynomial.aeval (fun _ : Fin 2 => (Polynomial.X - 1 : Polynomial ℝ))).toLinearMap

theorem forest_diagonal_eval (p : MvPolynomial (Fin 2) ℝ) (w : ℂ) :
    (Polynomial.map Complex.ofRealHom (forest_diagonal_line p)).eval w =
      MvPolynomial.eval₂ Complex.ofRealHom (fun _ => w-1) p := by
  rw [Polynomial.eval_map]
  let e := Polynomial.eval₂RingHom Complex.ofRealHom w
  change e (MvPolynomial.eval₂ Polynomial.C (fun _ => (Polynomial.X-1 : Polynomial ℝ)) p) = _
  rw [MvPolynomial.eval₂_comp_left]
  have hc : e.comp Polynomial.C = Complex.ofRealHom := by
    ext x
    simp [e,Polynomial.eval₂RingHom]
  have hx : e ∘ (fun _ : Fin 2 => (Polynomial.X-1 : Polynomial ℝ)) = (fun _ => w-1) := by
    ext i
    simp [e,Polynomial.eval₂RingHom]
  rw [hc,hx]

theorem forest_diagonal_splits (p : MvPolynomial (Fin 2) ℝ) (hp : forest_real_stable p) :
    (forest_diagonal_line p).Splits := by
  rcases hp with rfl|hp
  · simp
  apply Polynomial.Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
  intro z hz
  have he := (Polynomial.mem_roots (by
    intro h
    rw [h,Polynomial.roots_zero] at hz
    exact Multiset.notMem_zero _ hz)).mp hz
  rw [Polynomial.IsRoot.def,forest_diagonal_eval] at he
  have h0 : z.im = 0 := by
    rcases lt_trichotomy z.im 0 with h|h|h
    · have hh := congrArg (starRingEnd ℂ) he
      rw [MvPolynomial.eval₂_comp_left,map_zero] at hh
      have hc : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
        ext x
        simp
      rw [hc] at hh
      exact (hp _ (fun i => by simp [h]) hh).elim
    · exact h
    exact (hp _ (fun i => by simpa using h) he).elim
  exact ⟨z.re,by apply Complex.ext <;> simp [h0]⟩

theorem forest_diagonal_curvature (p : MvPolynomial (Fin 2) ℝ) (hp : forest_real_stable p) :
    let q := forest_diagonal_line p
    q.eval 0 * q.derivative.derivative.eval 0 ≤ (q.derivative.eval 0)^2 := by
  let D := fun q : Polynomial ℝ => (q.derivative.eval 0)^2 - q.eval 0 * q.derivative.derivative.eval 0
  have hmul (q r : Polynomial ℝ) (hq : 0 ≤ D q) (hr : 0 ≤ D r) : 0 ≤ D (q*r) := by
    have he : D (q*r) = D q * (r.eval 0)^2 + D r * (q.eval 0)^2 := by
      simp only [D,Polynomial.derivative_mul,map_add,Polynomial.eval_mul,Polynomial.eval_add]
      ring
    rw [he]
    exact add_nonneg (mul_nonneg hq (sq_nonneg _)) (mul_nonneg hr (sq_nonneg _))
  have hprod (s : Multiset ℝ) :
      0 ≤ D (s.map (fun x => Polynomial.X-Polynomial.C x)).prod := by
    induction s using Multiset.induction_on with
    | empty => simp [D]
    | @cons x s ih =>
      rw [Multiset.map_cons,Multiset.prod_cons]
      exact hmul _ _ (by simp [D]) ih
  apply sub_nonneg.mp
  change 0 ≤ D (forest_diagonal_line p)
  rw [(forest_diagonal_splits p hp).eq_prod_roots]
  exact hmul _ _ (by simp [D]) (hprod _)
