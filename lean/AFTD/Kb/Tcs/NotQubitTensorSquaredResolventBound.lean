import AFTD.Prelude

/-!
# not_qubit_tensor_squared_resolvent_bound

Topic: quantum   Node: c1d667ffe5c9

Provenance: original. Related work: Scalar spectral test for an intermediate inequality on OP-3544, inspired by the loss in arXiv:2612.14414 Eq. (3). Tensor a traceless basis of size r with diag(u,1,…,1) divided by √t. The multiplicities refer to the row Gram spectrum in a maximally entangled basis. IN-2187, experiments 65752 and 65753. Only the scalar inequality is at issue here.

The following proposed scalar inequality is false. For every integer r ≥ 2 and real u ≥ 1, put m = r, t = u² + m − 1, d = (m−1)(u−1)²/(mt), and f(x) = ((1−x)/(1+x))². Then m²d is at most twice the sum of (m−1) f(mu²/t), (m²−m−1) f(m/t), and f(((m−1)u+1)²/(mt)).
-/

theorem not_qubit_tensor_squared_resolvent_bound :
    ¬ (∀ (r : ℕ), 2 ≤ r → ∀ (u : ℝ), 1 ≤ u →
    let m : ℝ := r
    let t := u^2 + m - 1
    let d := (m-1)*(u-1)^2/(m*t)
    let f := fun x : ℝ => ((1-x)/(1+x))^2
    m^2*d ≤ 2*((m-1)*f (m*u^2/t) + (m^2-m-1)*f (m/t) +
      f (((m-1)*u+1)^2/(m*t)))) := by
  intro h
  have e := h 14 (by decide) 3 (by norm_num)
  norm_num at e
