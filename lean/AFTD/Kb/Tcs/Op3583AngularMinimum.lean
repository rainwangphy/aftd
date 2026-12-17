import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583AngularActionExists
import AFTD.Kb.Tcs.Op3583AngularAction
import AFTD.Kb.Tcs.Op3583LinearDerivative
import AFTD.Kb.Tcs.Op3583PositiveTransport

/-!
# op3583_angular_minimum

Topic: combinatorics   Node: 8427aef71e27

Provenance: helper lemma. OP-3583, arXiv:2612.17520, Conjecture 4.3. New comparison via radial transport and cancellation over all radii.

At a minimum on [−1,1] the negative spherical Laplacian of a polynomial is nonpositive. Follow op3583_angular_action_exists with op3583_linear_derivative. At either endpoint only the one-sided first derivative sign is needed. In the interior the derivative vanishes and the second derivative is nonnegative.
-/

open Polynomial Finset in
theorem op3583_angular_minimum (d : ℝ) (hd : 2 ≤ d) (P : ℝ[X]) (z : ℝ) (hz : |z| ≤ 1)
    (h : ∀ u : ℝ, |u| ≤ 1 → P.eval z ≤ P.eval u) :
    ∃ A, op3583_angular_action d z A ∧ A (fun y => P.eval y) ≤ 0 := DistanceAux.AngularMinimum d hd P z hz h
