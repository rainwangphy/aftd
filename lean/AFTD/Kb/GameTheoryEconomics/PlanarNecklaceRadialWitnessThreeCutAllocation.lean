import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PlanarNecklaceRadialWitness

/-!
# planar_necklace_radial_witness_three_cut_allocation

Topic: fair_division   Node: 4725eae16d32

Provenance: helper lemma. Explicit matching allocation for the OP-436 counterexample, AFTD experiment 56965.

Three strict cuts with affine forms y+1, −x−1 and y−2x+1 and the displayed owner table allocate each agent one red and six blue points on the 21-point witness. No input point lies on a cut.
-/

theorem planar_necklace_radial_witness_three_cut_allocation :
    let region (p : ℤ × ℤ) := (decide (0 < p.2 + 1)).toNat +
      2 * (decide (0 < -p.1 - 1)).toNat + 4 * (decide (0 < -2*p.1+p.2+1)).toNat
    let owner (p : ℤ × ℤ) := ([0,1,0,0,0,2,2,1] : List ℕ)[region p]?.getD 0
    (∀ p ∈ planar_necklace_radial_witness,
      p.2 + 1 ≠ 0 ∧ -p.1 - 1 ≠ 0 ∧ -2*p.1+p.2+1 ≠ 0) ∧
    ∀ g : Fin 3,
      ((planar_necklace_radial_witness.take 3).filter (fun p => owner p == g.val)).length = 1 ∧
      ((planar_necklace_radial_witness.drop 3).filter (fun p => owner p == g.val)).length = 6 := by decide
