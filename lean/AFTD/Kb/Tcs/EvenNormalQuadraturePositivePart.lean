import AFTD.Prelude

/-!
# even_normal_quadrature_positive_part

Topic: online_algorithms   Node: d764990ebccf

Provenance: helper lemma. Standard Gaussian quadrature for the monic probabilists’ Hermite polynomials, NIST DLMF §§3.5(v), 18.3 and the weight formula in DOI 10.1007/s10543-019-00758-3, §2.3. The normal weight has total mass one.

For 2r-node standard normal quadrature, sum the contributions of the positive nodes. With the monic probabilists’ polynomial H of degree 2r, each positive real root z contributes z(2r)!/H′(z)².
-/

open Finset Filter

noncomputable def even_normal_quadrature_positive_part (r : ℕ) : ℝ := by
  classical
  let H : Polynomial ℝ := (Polynomial.hermite (2*r)).map (Int.castRingHom ℝ)
  exact ∑ z ∈ H.roots.toFinset.filter (fun z => 0 < z),
    ((2*r).factorial : ℝ)*z/(H.derivative.eval z)^2
