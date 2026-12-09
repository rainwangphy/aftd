import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PlanarNecklaceRadialWitness

/-!
# planar_necklace_radial_witness_general_position

Topic: fair_division   Node: 3c1cf2e4e0f3

Provenance: helper lemma. AFTD experiments 56956–56958, testing arXiv:2610.27956, §4 Conjecture 2 and §5.3 Conjecture 3. The input and the four-point exclusion certificate were constructed here.

Every triple of the 21 listed points has nonzero signed area, so no three are collinear.
-/

theorem planar_necklace_radial_witness_general_position :
    ∀ i j k : Fin 21, i < j → j < k →
      let p := planar_necklace_radial_witness[i.val]?.getD (0,0)
      let q := planar_necklace_radial_witness[j.val]?.getD (0,0)
      let r := planar_necklace_radial_witness[k.val]?.getD (0,0)
      (q.1 - p.1) * (r.2 - p.2) ≠ (q.2 - p.2) * (r.1 - p.1) := by decide
