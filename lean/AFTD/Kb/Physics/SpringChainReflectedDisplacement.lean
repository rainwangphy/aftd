import AFTD.Prelude
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# spring_chain_reflected_displacement

Topic: classical_mechanics   Node: d01dda4e7cd8

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

For spectral data V of a free chain with symmetric mass and stiffness lists and strictly increasing squared frequencies, reflection of a mode of index j multiplies its displacement by (−1)^j.
-/

theorem spring_chain_reflected_displacement {n : ℕ}
    {x m : Fin (n+1) → ℝ} {k : Fin n → ℝ}
    (V : CradleCuts.Spectral x m k) (hx : StrictMono x)
    (mm : ∀ i, m i.rev=m i) (km : ∀ i, k i.rev=k i)
    (i j : Fin (n+1)) : V.v i.rev j=(-1:ℝ)^j.val*V.v i j := by
  have e : CradleCuts.eig m k (x j) (fun i => V.v i j) := V.col j
  have er : CradleCuts.eig m k (x j) (fun i => V.v i.rev j) := by
    intro l
    have r := e l.rev
    exact Eq.trans
      (Finset.sum_congr rfl fun p _ =>
        id
          (Eq.mpr
            (id
              (congrArg (fun _a => spring_chain_stiffness k l p * (fun i => V.v i.rev j) p = _a * V.v p.rev j)
                (CradleCuts.refl_entry km l p)))
            (Eq.refl (spring_chain_stiffness k l p * (fun i => V.v i.rev j) p))))
      (Eq.mp
        (congrArg
          (fun _a => ∑ i_1, spring_chain_stiffness k l.rev (Fin.revPerm i_1) * V.v (Fin.revPerm i_1) j = (x j) * (_a * V.v l.rev j))
          (mm l))
        (Eq.mp
          (congrArg (fun _a => _a = (x j) * (m l.rev * V.v l.rev j))
            (Eq.symm (Equiv.sum_comp Fin.revPerm fun p => spring_chain_stiffness k l.rev p * V.v p j)))
          r))
  have h0 : (fun (t : Fin (n+1)) => V.v t.rev j) 0 = V.v (Fin.last n) j * (fun (t : Fin (n+1)) => V.v t j) 0 := by
    show V.v (0 : Fin (n+1)).rev j = V.v (Fin.last n) j * V.v 0 j
    rw [Fin.rev_zero, V.init j, mul_one]
  have prop := CradleCuts.proportional V.hk er e h0 i
  have hp : CradleWave.s V j = (-1:ℝ)^j.val := CradleWave.parity V hx j
  change V.v (Fin.last n) j = (-1:ℝ)^j.val at hp
  exact Eq.trans prop (by rw [hp])
