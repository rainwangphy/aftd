import AFTD.Prelude
import AFTD.Kb.Tcs.Op3950ZonalBridge
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.Op3583AngularAction
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Tcs.Op3583FisherGram
import AFTD.Kb.Tcs.SphericalZonalTerm

/-!
# op3853_angular_parity

Topic: combinatorics   Node: a3c5024b1340

Provenance: helper lemma. Helper for antipodal_distance_potential_projective_rigidity (OP-3853), an antipodal extension of the distance potential bound in arXiv:2612.17520 §4.4. This proof uses the AFTD OP-3583 radial transport technique of 2026-12-17.

In dimension d≥2, suppose H starts with the constant one, has the prescribed angular eigenvalues through order p and expands shifted powers with the prescribed radial coefficients. Then each mode m≤p satisfies Hₘ(−z)=(−1)ᵐHₘ(z) on the real line.
-/

theorem op3853_angular_parity (d p : ℕ) (hd : 2 ≤ d) (H : ℕ → ℝ → ℝ)
    (h0 : H 0 = fun _ => 1)
    (hact : ∀ m ≤ p, ∀ z A, op3583_angular_action d z A →
      A (H m) = (m:ℝ)*(m+(d:ℝ)-2)*H m z)
    (hexp : ∀ m ≤ p, ∀ t ≥ 1, ∀ u : ℝ, (t-u)^m =
      ∑ j ∈ Finset.range (m+1), op3583_expansion_coefficient d m j t * H (m-j) u) :
    ∀ m ≤ p, ∀ z : ℝ, H m (-z) = (-1:ℝ)^m * H m z := by
  obtain ⟨b,hb⟩ := op3950_zonal_bridge d p hd H hact (fun k hk => hexp k hk 1 le_rfl)
  intro m hm z
  by_cases h : m = 0
  · simp [h,h0]
  have eq := (hb m hm).1
  have nz : b m ≠ 0 := by
    intro e
    have one := (spherical_zonal_term_one d m hd).1
    rw [eq,e,zero_mul] at one
    exact zero_ne_one one
  have sign : (if m%2 = 0 then 1 else (-1:ℝ)) = (-1:ℝ)^m := by
    rcases Nat.even_or_odd m with he | ho
    · rw [if_pos (Nat.even_iff.mp he),he.neg_one_pow]
    rw [if_neg (Nat.not_even_iff_odd.mpr ho ∘ Nat.even_iff.mpr),ho.neg_one_pow]
  apply mul_left_cancel₀ nz
  rw [←eq,mul_left_comm (b m),←eq,ZonalShift.parity d m hd,sign]
