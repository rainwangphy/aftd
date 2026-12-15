import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583QuarticTrace
import AFTD.Kb.Tcs.Op3583QuarticHomogeneous

/-!
# op3583_quartic_moments

Topic: combinatorics   Node: 123cbe1bd0a8

Provenance: helper lemma. Helper for the eighth-power case of OP-3583, arXiv:2612.17520, Conjecture 4.3.

For positive t and N in dimension d ≥ 2, a constant sum of the fourth powers of z_i minus t times the projections onto v_i on the unit sphere forces all four displayed weighted moment sums to vanish for each unit direction.
-/

open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

theorem op3583_quartic_moments {d N : ℕ} (hd : 2 ≤ d)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (z : Fin N → ℝ)
    (t : ℝ) (ht : 0 < t)
    (hc : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
      (∑ i, (z i - t * inner ℝ x (v i))^4) = K) (hN : 0 < N)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    let y := fun i => inner ℝ u (v i)
    let X := fun i => ‖v i‖^2
    let D := (d : ℝ)+2
    let E := (d : ℝ)+4
    (∑ i, (D*z i^2+3*t^2*X i)*z i*y i) = 0 ∧
    (∑ i, (E*z i^2+t^2*X i)*((d : ℝ)*y i^2-X i)) = 0 ∧
    (∑ i, z i*(D*y i^3-3*X i*y i)) = 0 ∧
    (∑ i, (D*E*y i^4-6*D*X i*y i^2+3*X i^2)) = 0 := by
  intro y X D E
  obtain ⟨k,hk⟩ := op3583_quartic_homogeneous v z t ht hc hN
  let e := fun j : Fin d => EuclideanSpace.single j (1 : ℝ)
  have hL : (∑ i, (D*z i^2+3*t^2*X i)*z i*y i) = 0 := by
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    rw [mul_zero,mul_sum]
    simp_rw [← mul_assoc]
    have h := fun i => (op3583_quartic_trace (z i) (t^2) k (v i) u).1
    dsimp only [D,X,y]
    simp_rw [← h]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,(hk _).1,(hk _).1,(hk _).1]
    ring
  have hA (x : EuclideanSpace ℝ (Fin d)) :
      (∑ i, (12*(E*z i^2+t^2*X i)*(inner ℝ x (v i))^2 +
      (12*z i^2*X i-4*D*k)*‖x‖^2)) = 0 := by
    have h := fun i => (op3583_quartic_trace (z i) (t^2) k (v i) x).2
    dsimp only [D,E,X]
    simp_rw [← h]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,
      (hk _).2,(hk _).2,(hk _).2,(hk _).2]
    ring
  have hB : (∑ i, (12*(E*z i^2+t^2*X i)*X i +
      (d : ℝ)*(12*z i^2*X i-4*D*k))) = 0 := by
    have h := sum_eq_zero (s := univ) (fun j _ => hA (e j))
    rw [sum_comm] at h
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro i _
    simp [e,EuclideanSpace.inner_single_left,sum_add_distrib,← mul_sum,
      ← EuclideanSpace.real_norm_sq_eq,X]
    ring
  have hA' := hA u
  rw [hu] at hA'
  have hQ : (∑ i, (E*z i^2+t^2*X i)*((d : ℝ)*y i^2-X i)) = 0 := by
    apply mul_left_cancel₀ (by norm_num : (12:ℝ) ≠ 0)
    calc
      _ = _ := (show 12 * (∑ i, (E*z i^2+t^2*X i)*((d : ℝ)*y i^2-X i)) =
          (d : ℝ)*(∑ i, (12*(E*z i^2+t^2*X i)*(inner ℝ u (v i))^2 +
            (12*z i^2*X i-4*D*k)*(1:ℝ)^2)) -
          ∑ i, (12*(E*z i^2+t^2*X i)*X i+(d : ℝ)*(12*z i^2*X i-4*D*k)) from by
        rw [mul_sum,mul_sum,← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        dsimp only [y]
        ring)
      _ = _ := by rw [hA',hB]; ring
  refine ⟨hL,hQ,?_,?_⟩
  · have ho := (hk u).1
    rw [hu] at ho
    apply mul_left_cancel₀ (by positivity : t^2 ≠ 0)
    rw [mul_zero,← sub_self (0:ℝ)]
    conv_rhs => lhs; rw [← mul_zero D,← ho]
    conv_rhs => rhs; rw [← hL]
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [y]
    ring
  · have hv := (hk u).2
    rw [hu] at hv
    have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    apply mul_left_cancel₀ (by positivity : (d : ℝ)*t^2 ≠ 0)
    rw [mul_zero]
    have hh := congrArg (fun a : ℝ => (d : ℝ)*D*E*a) hv
    have hi := congrArg (fun a : ℝ => 6*D*a) hQ
    have hj := congrArg (fun a : ℝ => (E/4:ℝ)*a) hB
    refine Eq.trans ?_ (show _ = (0:ℝ) from (congrArg₂ (· - ·) (congrArg₂ (· - ·) hh hi) hj).trans (by ring))
    simp only [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [D,E,y]
    ring
