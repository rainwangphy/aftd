import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.SpringChainIntervalNormComparison
import AFTD.Kb.Physics.SpringChainResolventParityComparison
import AFTD.Kb.Physics.SpringChainFactorBound
import AFTD.Kb.Physics.SpringChainRemoteWeightRatioIdentity
import AFTD.Kb.Physics.SpringChainRemoteProdBound
import AFTD.Kb.Physics.SymmetricSpringChainFirstGapInstability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique

/-!
# spring_chain_remote_weight_ratio

Topic: classical_mechanics   Node: b69e9ceeb5be

Provenance: helper lemma. OP-3551, uniform contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Extending the length-independent argument to gap cap three.

On frequency grids starting at zero with spacing at least 1/100 and maximum Bn, displacements of size ≤4 only at frequencies ≥n/B on both grids, scale the new weights to match the old atom at zero. For uⱼ≤n/(2B) the absolute relative change in weight is at most R times (uⱼ/(Bn))² with R depending only on B. In the product formula for the ratio to the zero atom, each changed index l contributes (v_l²/u_l²)(u_l²−uⱼ²)/(v_l²−uⱼ²). Its log is O_B(uⱼ²/n³). Sum over at most n indices and exponentiate.
-/

set_option maxHeartbeats 700000

theorem spring_chain_remote_weight_ratio (B : ℝ) (pb : 1 ≤ B) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {n : ℕ}, 1 ≤ n →
    ∀ {u v m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ},
    ∀ (V : CradleCuts.Spectral (fun i => u i^2) m k)
      (W : CradleCuts.Spectral (fun i => v i^2) M K),
    u 0=0 → v 0=0 →
    (∀ i j : Fin (n+1), i ≤ j → ((j.val:ℝ)-i.val)/100 ≤ u j-u i) →
    (∀ i j : Fin (n+1), i ≤ j → ((j.val:ℝ)-i.val)/100 ≤ v j-v i) →
    (∀ j, |v j-u j| ≤ 4) →
    (∀ i, u i ≤ B*n) → (∀ i, v i ≤ B*n) →
    (∀ i, u i ≠ v i → (n:ℝ)/B ≤ u i ∧ (n:ℝ)/B ≤ v i) →
    ∀ c : ℝ, 0<c → c*W.p 0=V.p 0 →
    ∀ j, u j ≤ (n:ℝ)/(2*B) →
      (B*n)^2 * |c*W.p j-V.p j| ≤ R*u j^2*V.p j := by
  obtain ⟨R,hR,h⟩ := spring_chain_remote_prod_bound B pb
  refine ⟨R,hR,?_⟩
  intro n pn u v m M k K V W u0 v0 su sv short top top' far c cp scale j low
  have p := V.pp j
  by_cases hj : j=0
  · subst j
    rw [scale,sub_self,abs_zero,mul_zero]
    have : 0<R := by linarith
    positivity
  have s := h pn u0 v0 su sv short top top' far j hj low
  rw [←spring_chain_remote_weight_ratio_identity pn B pb V W u0 v0 su sv far cp scale j hj low] at s
  have a := mul_le_mul_of_nonneg_right s p.le
  have d : |c*W.p j/V.p j-1| *V.p j = |c*W.p j-V.p j| := by
    simpa [abs_of_pos p,sub_mul,div_mul_cancel₀ _ p.ne'] using
      (abs_mul (c*W.p j/V.p j-1) (V.p j)).symm
  rwa [mul_assoc ((B*n)^2),d] at a
