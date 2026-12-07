import AFTD.Prelude
import AFTD.Kb.Tcs.OseHilbertDistortionFiniteDetermination
import AFTD.Kb.Tcs.EmbedsIntoHilbertWithDistortion

/-!
# ose_homogeneous_monoid_distortion_finite_cover

Topic: algorithms   Node: d6ef58810a2e

Provenance: helper lemma. Monochromatic homothetic copies for finite colorings of an additive commutative monoid, mathlib Combinatorics.exists_mono_homothetic_copy. Finite determination of Hilbert distortion: arXiv:1602.08426, Lemma 2.9(I). Application to OP-1304.

Let X be a metric space and an additive commutative monoid on the same type. Suppose for every natural n and all x,y,b in X the distance between n • x + b and n • y + b equals n times dist(x,y). Let k be a natural number, let U : Fin k → Set X be a cover of X, and let D be a nonnegative real. If each U i with its induced metric satisfies EmbedsIntoHilbertWithDistortion (U i) D, then EmbedsIntoHilbertWithDistortion X D.
-/

theorem ose_homogeneous_monoid_distortion_finite_cover.{u} (X : Type u)
    [MetricSpace X] [AddCommMonoid X]
    (hd : ∀ (n : ℕ) (x y b : X), dist (n • x+b) (n • y+b) = (n:ℝ)*dist x y)
    (k : ℕ) (U : Fin k → Set X) (hcov : (⋃ i,U i)=Set.univ)
    (D : ℝ) (hD : 0 ≤ D) (hU : ∀ i, EmbedsIntoHilbertWithDistortion (U i) D) :
    EmbedsIntoHilbertWithDistortion X D := by
  classical
  have hmem (x : X) : ∃ i, x ∈ U i :=
    Set.mem_iUnion.mp (show x ∈ ⋃ i,U i by rw [hcov]; trivial)
  choose color hc using hmem
  apply ose_hilbert_distortion_finite_determination X D hD
  intro s
  obtain ⟨a,ha,b,i,hi⟩ := Combinatorics.exists_mono_homothetic_copy s color
  let g (x : (s : Set X)) : U i := ⟨a • x.val+b,(hi x.val x.property) ▸ hc _⟩
  have hg (x y : (s : Set X)) : dist (g x) (g y)=(a:ℝ)*dist x y := hd _ _ _ _
  obtain ⟨H,M,I,C,F,hF⟩ := hU i
  have hp : (0:ℝ)<a := by exact_mod_cast ha
  refine ⟨H,M,I,C,fun x => (a:ℝ)⁻¹ • F (g x),?_⟩
  intro x y
  obtain ⟨hl,hu⟩ := hF (g x) (g y)
  rw [hg] at hl hu
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),←div_eq_inv_mul]
  constructor
  · exact (le_div_iff₀ hp).mpr (by simpa [mul_comm] using hl)
  · exact (div_le_iff₀ hp).mpr (by simpa [mul_left_comm,mul_assoc,mul_comm] using hu)
