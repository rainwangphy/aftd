import AFTD.Prelude

/-!
# flat_observable_product_interval

Topic: quantum   Node: f68a4ab7ed12

Provenance: helper lemma. OP-4066. Matrix interval test for the projected product operator in flat_observable_spectral_rounding. The intended endpoints are −1/r and c.

For a square complex matrix T indexed by a finite type and real c,p, if T+pI and cI−T are positive semidefinite, then (c−p)T+pcI−T² is positive semidefinite.
-/

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

theorem flat_observable_product_interval {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) (c p : ℝ)
    (lo : open scoped ComplexOrder in (T + (p : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef)
    (hi : open scoped ComplexOrder in ((c : ℂ) • (1 : Matrix ι ι ℂ) - T).PosSemidef) :
    open scoped ComplexOrder in
      ((((c-p : ℝ) : ℂ) • T + ((p*c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) - T*T).PosSemidef := by
  have cm : Commute (T+(p:ℂ) • (1:Matrix ι ι ℂ)) ((c:ℂ) • (1:Matrix ι ι ℂ)-T) := by
    unfold Commute SemiconjBy
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one]
    module
  have h := (Commute.mul_nonneg lo.nonneg hi.nonneg cm).posSemidef
  rw [show (T+(p:ℂ) • (1:Matrix ι ι ℂ)) * ((c:ℂ) • (1:Matrix ι ι ℂ)-T) = ((((c-p:ℝ):ℂ) • T + ((p*c:ℝ):ℂ) • (1:Matrix ι ι ℂ)) - T*T) from by
    simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one]
    push_cast
    module] at h
  exact h
