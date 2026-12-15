import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583QuarticMoments

/-!
# op3583_quartic_row_sum

Topic: combinatorics   Node: 8712797fc482

Provenance: helper lemma. Helper for the eighth-power case of OP-3583, arXiv:2612.17520, Conjecture 4.3.

For the normalized quartic potential constant on the unit sphere, the displayed test polynomial summed over all points equals N times 2(d+3)/d in every unit direction.
-/

open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

theorem op3583_quartic_row_sum {d N : ℕ} (hd : 2 ≤ d)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (z : Fin N → ℝ)
    (t : ℝ) (ht : 0 < t)
    (hc : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
      (∑ i, (z i - t * inner ℝ x (v i))^4) = K) (hN : 0 < N)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    let y := fun i => inner ℝ u (v i)
    let X := fun i => ‖v i‖^2
    let D := (d : ℝ)+2
    let E := (d : ℝ)+4
    let b := 8*D/(D+3*t^2)
    let e := 4*((d : ℝ)^2+4*d+6)/((d : ℝ)*(E+t^2))
    let T := 2*((d : ℝ)+3)/(d : ℝ)
    (∑ i, ((D*y i^2+2*z i*y i-X i)^2 + T*(1-X i^2) +
      (z i^2-X i)*(b*z i*y i+e*((d : ℝ)*y i^2-X i)-4*y i^2))) = N*T := by
  intro y X D E b e T
  obtain ⟨h1,h2,h3,h4⟩ := op3583_quartic_moments hd v z t ht hc hN u hu
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  trans ∑ i, (T + 8/(D+3*t^2)*((D*z i^2+3*t^2*X i)*z i*y i) +
    e/E*((E*z i^2+t^2*X i)*((d : ℝ)*y i^2-X i)) +
    4*(z i*(D*y i^3-3*X i*y i)) + D/E*(D*E*y i^4-6*D*X i*y i^2+3*X i^2))
  · apply sum_congr rfl
    intro i _
    dsimp only [b,e,T,D,E]
    field_simp
    ring
  · rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,
      ← mul_sum,← mul_sum,← mul_sum,← mul_sum,h1,h2,h3,h4]
    simp
