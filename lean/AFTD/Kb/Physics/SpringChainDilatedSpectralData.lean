import AFTD.Prelude
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainStiffness

/-!
# spring_chain_dilated_spectral_data

Topic: classical_mechanics   Node: 41e24e61cbf9

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Keep the spectral weights and modes exactly. Pull a common factor s² through the stiffness sum in each eigenvector equation.

For every free spring spectral system V with squared frequencies uⱼ², masses m and springs k, and s>0, there is a spectral system with squared frequencies (suⱼ)², masses m and springs s²k with the same weights and mode entries as V.
-/

open Finset

theorem spring_chain_dilated_spectral_data {n : ℕ} {u m : Fin (n+1) → ℝ} {k : Fin n → ℝ}
    (V : CradleCuts.Spectral (fun j => u j^2) m k) (s : ℝ) (ps : 0 < s) :
    ∃ W : CradleCuts.Spectral (fun j => (s*u j)^2) m (fun i => s^2*k i),
      W.p=V.p ∧ W.v=V.v := by
  refine ⟨⟨V.v,V.p,V.hm,(fun i => mul_pos (pow_pos ps _) (V.hk i)),V.pp,?_,
    V.init,V.dc,V.last,V.orth,V.complete⟩,rfl,rfl⟩
  intro j i
  have eq (l : Fin (n+1)) :
      spring_chain_stiffness (fun d => s^2*k d) i l = s^2*spring_chain_stiffness k i l := by
    simp only [spring_chain_stiffness,Matrix.of_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [eq,mul_assoc (s^2),←mul_sum,V.col j i]
  ring
