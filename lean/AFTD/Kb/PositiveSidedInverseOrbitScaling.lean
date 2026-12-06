import AFTD.Prelude
import AFTD.Kb.PositiveInverseQuadraticErrorScalingLimit

/-!
# positive_sided_inverse_orbit_scaling

Topic: analysis   Node: eacaeb9b4e90

Provenance: helper lemma. One-sided inverse-window asymptotics for OP-3076

For a real map fixing r, a backward orbit converging to r on a specified side and satisfying an eventual quadratic one-sided remainder with slope greater than one has a strictly positive finite limit after rescaling its distance from r by successive powers of that slope.
-/

open Filter
open scoped Topology

namespace CVInverseWork
theorem eventual_inverse_error_limit
    (d : ℕ → ℝ) (lam K : ℝ) (hlam : 1<lam) (hK : 0≤K)
    (hd : ∀ n, 0<d n) (hdlim : Tendsto d atTop (nhds 0))
    (herr : ∀ᶠ n in atTop, |lam*d (n+1)-d n|≤K*(d (n+1))^2) :
    ∃ z : ℝ, 0<z ∧ Tendsto (fun n : ℕ => lam^n*d n) atTop (nhds z) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp herr
  let e (n : ℕ) := d (n+N)
  have hepos (n : ℕ) : 0<e n := hd (n+N)
  have helim : Tendsto e atTop (nhds 0) := hdlim.comp (tendsto_add_atTop_nat N)
  have heerr (n : ℕ) : |lam*e (n+1)-e n|≤K*(e (n+1))^2 := by
    have h := hN (n+N) (Nat.le_add_left _ _)
    dsimp [e]
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  obtain ⟨z,hz,hzlim⟩ := positive_inverse_quadratic_error_scaling_limit e lam K hlam hK hepos helim heerr
  have hlam0 : 0<lam := by linarith
  refine ⟨lam^N*z,mul_pos (pow_pos hlam0 _) hz,?_⟩
  apply (tendsto_add_atTop_iff_nat N).mp
  have h := hzlim.const_mul (lam^N)
  convert h using 1
  ext n
  dsimp [e]
  rw [pow_add]
  ring
end CVInverseWork
open CVInverseWork

theorem positive_sided_inverse_orbit_scaling (f : ℝ → ℝ) (r lam C σ : ℝ) (s : Set ℝ)
    (hlam : 1<lam) (hC : 0≤C) (hsign : σ=1 ∨ σ= -1) (hfix : f r=r)
    (z : ℕ → ℝ) (hzpos : ∀ n, 0<σ*(z n-r)) (hzmem : ∀ n, z n∈s)
    (hzlim : Tendsto z atTop (nhds r)) (hrec : ∀ n, f (z (n+1))=z n)
    (hrem : ∀ᶠ x in nhdsWithin r s, |f x-f r-lam*(x-r)| ≤ C*|x-r|^2) :
    ∃ a : ℝ, 0<a ∧ Tendsto (fun n : ℕ => lam^n*|z n-r|) atTop (nhds a) := by
  let d (n : ℕ) := σ*(z n-r)
  have hσ : |σ|=1 := by rcases hsign with h|h <;> rw [h] <;> norm_num
  have hσneg : |-σ|=1 := by rw [abs_neg,hσ]
  have hpos (n : ℕ) : 0<d n := hzpos n
  have habs (n : ℕ) : |z n-r|=d n := by
    have h := abs_of_pos (hpos n)
    dsimp [d] at h ⊢
    rw [abs_mul,hσ,one_mul] at h
    exact h
  have hdlim : Tendsto d atTop (nhds 0) := by
    have h : Tendsto (fun n : ℕ => σ*(z n-r)) atTop (nhds (σ*(r-r))) :=
      (hzlim.sub (tendsto_const_nhds (x := r))).const_mul σ
    simpa [d] using h
  have hstep : Tendsto (fun n : ℕ => z (n+1)) atTop (nhdsWithin r s) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hzlim.comp (tendsto_add_atTop_nat 1),Eventually.of_forall (fun n => hzmem (n+1))⟩
  have herr : ∀ᶠ n in atTop, |lam*d (n+1)-d n| ≤ C*(d (n+1))^2 := by
    filter_upwards [hstep.eventually hrem] with n hn
    rw [hfix,hrec n] at hn
    have eqn : lam*d (n+1)-d n = -σ*(z n-r-lam*(z (n+1)-r)) := by dsimp [d]; ring
    rw [eqn,abs_mul,hσneg,one_mul]
    rw [←habs (n+1)]
    exact hn
  obtain ⟨a,ha,halim⟩ := eventual_inverse_error_limit d lam C hlam hC hpos hdlim herr
  refine ⟨a,ha,?_⟩
  simpa only [habs] using halim
