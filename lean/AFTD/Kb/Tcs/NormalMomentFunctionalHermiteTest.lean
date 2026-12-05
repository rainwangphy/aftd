import AFTD.Prelude

/-!
# normal_moment_functional_hermite_test

Topic: online_algorithms   Node: 4c8539c6b781

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

For any real linear functional on polynomials satisfying the standard-normal integration by parts identity, testing a polynomial times the degree-n probabilists’ Hermite polynomial equals testing its nth derivative.
-/

open Finset Polynomial

theorem normal_moment_functional_hermite_test
    (L : Polynomial ℝ →ₗ[ℝ] ℝ) (hL : ∀ P : Polynomial ℝ,L (X*P)=L P.derivative)
    (n : ℕ) (P : Polynomial ℝ) :
    L (((hermite n).map (Int.castRingHom ℝ))*P)=L (Polynomial.derivative^[n] P) := by
  induction n generalizing P with
  | zero => simp [hermite_zero]
  | succ n ih =>
    let H := (hermite n).map (Int.castRingHom ℝ)
    have h := hL (H*P)
    rw [derivative_mul,map_add,← mul_assoc] at h
    simp only [hermite_succ,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_X,
      ← derivative_map,sub_mul,map_sub,Function.iterate_succ_apply]
    rw [← ih P.derivative]
    change L ((X*H)*P)-L (H.derivative*P)=L (H*P.derivative)
    linarith only [h]
