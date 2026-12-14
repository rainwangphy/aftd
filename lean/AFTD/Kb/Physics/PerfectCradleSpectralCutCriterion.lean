import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainFromSpectralCuts
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# perfect_cradle_spectral_cut_criterion

Topic: classical_mechanics   Node: e09714fbc475

Provenance: helper lemma. Helper for the arbitrary-length upper direction of AFTD OP-3551. The inverse construction for free chains is in arXiv:2008.01685, Sections III–V. Related inverse spectral weights for persymmetric Jacobi matrices are in arXiv:1110.6474 and arXiv:1605.00708. Here the discrete orthogonal-polynomial sums are written directly as reciprocals of products across subsets, for a reduction to scalar inequalities.

For every n,D and real R, existence of a reflection-symmetric positive free chain with odd frequency gaps ≤D and contrast ≤R is equivalent to existence of frequencies starting at zero with those gaps satisfying the following scalar inequalities. Define Z(S,s) as the sum over s-element subsets I of S of the reciprocals of products of absolute squared-frequency differences across the cut I,S∖I. Set U_s=Z(all,s), V_s=Z(all except zero,s), f_i=V_i²/(U_i U_{i+1}), g_i=V_i V_{i+1}/U_{i+1}². Require f_i≤R f_j for all mass indices and g_i≤R g_j for all spring indices.
-/

theorem perfect_cradle_spectral_cut_criterion (n D : ℕ) (R : ℝ) :
    (∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      is_odd_gap_symmetric_spring_chain n D m k ∧ spring_chain_contrast m k ≤ R) ↔
    ∃ ω : Fin (n+1) → ℝ, ω 0 = 0 ∧
      (∀ i : Fin n, ∃ t : ℕ, Odd t ∧ t ≤ D ∧ ω i.succ - ω i.castSucc = (t:ℝ)) ∧
      (let Z := fun (S : Finset (Fin (n+1))) (s : ℕ) =>
        ∑ I ∈ S.powersetCard s, (∏ i ∈ I, ∏ j ∈ S \ I, |(ω i)^2 - (ω j)^2|)⁻¹
       let U := Z Finset.univ
       let V := Z (Finset.univ.erase 0)
       let f := fun i : Fin (n+1) => V i.val ^ 2 / (U i.val * U (i.val+1))
       let g := fun i : Fin n => V i.val * V (i.val+1) / U (i.val+1)^2
       (∀ i j, f i ≤ R * f j) ∧ ∀ i j, g i ≤ R * g j) := by
  constructor
  · rintro ⟨m,k,⟨hm,hk,sm,sk,ω,h0,det,hg⟩,le⟩
    refine ⟨ω,h0,hg,?_⟩
    have hw : StrictMono ω := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      obtain ⟨t,p,_,e⟩ := hg i
      apply sub_pos.mp
      rw [e]
      exact_mod_cast p.pos
    have nn (i : Fin (n+1)) : 0 ≤ ω i := h0 ▸ hw.monotone (Fin.zero_le i)
    let x := fun i => (ω i)^2
    have hx : StrictMono x := fun i j e => (sq_lt_sq₀ (nn i) (nn j)).mpr (hw e)
    have z : x 0 = 0 := by simp [x,h0]
    obtain ⟨a,b,c,d,e⟩ := CradleCuts.spectrum x z hx
    obtain ⟨t,p,u,v⟩ := symmetric_spring_chain_spectrum_unique x m _ k _ z hx.injective
      hm hk a b sm sk c d det e
    obtain ⟨l,r⟩ := (spring_chain_contrast_le_iff m k hm hk R).mp le
    dsimp only
    constructor
    · intro i j
      exact (u i).trans_le ((mul_le_mul_of_nonneg_left (l i j) p.le).trans_eq
        (by rw [mul_left_comm t R,← u j]; rfl))
    · intro i j
      exact (v i).trans_le ((mul_le_mul_of_nonneg_left (r i j) p.le).trans_eq
        (by rw [mul_left_comm t R,← v j]; rfl))
  · rintro ⟨ω,h0,hg,hm,hk⟩
    have h := spring_chain_from_spectral_cuts ω h0 hg
    exact ⟨_,_,h,(spring_chain_contrast_le_iff _ _ h.1 h.2.1 R).mpr ⟨hm,hk⟩⟩
