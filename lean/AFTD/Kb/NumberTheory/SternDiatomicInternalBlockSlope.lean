import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicFilteredGrowingMultiplier
import AFTD.Kb.NumberTheory.SternDiatomicInternalMomentCriterion
import AFTD.Kb.NumberTheory.SternDiatomicInternalStableRows
import AFTD.Kb.NumberTheory.SternDiatomicInternalEvenExchange
import AFTD.Kb.NumberTheory.SternDiatomicInternalOddExchange
import AFTD.Kb.NumberTheory.SternDiatomicInternalMomentTransfer
import AFTD.Kb.NumberTheory.SternDiatomicInternalLiftFrame

/-!
# stern_diatomic_internal_block_slope

Topic: elementary_number_theory   Node: 6ccc975a9fc2

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Proposed extension of ray estimates to internal binary blocks, for the remaining half-grid factor.

For the half-sum of three consecutive diatomic terms, let R(z) be the determinant at shift four and order 8z+6 divided modulo 128 by that at shift zero and order 8z+8. For every binary prefix k and every r-bit suffix s, possibly empty or padded with zeros, replacing the intervening eleven-bit block 01000001100 by 01001001100 increases R by 64 modulo 128.
-/

namespace DiatomicSlot.Pack
lemma exchange_all : Exchange := by
  intro z hz
  have ha := hz.1
  rcases (show z.a=0 ∨ z.a=1 by omega) with e|e
  · exact stern_diatomic_internal_even_exchange z hz e
  · exact stern_diatomic_internal_odd_exchange z hz e
end DiatomicSlot.Pack

theorem stern_diatomic_internal_block_slope (k r s : ℕ) (hs : s < 2^r) :
    let b := fun j : ℕ => (((sternDiatomic j+sternDiatomic (j+1)+sternDiatomic (j+2))/2 : ℕ) : ZMod 128)
    let H := fun h n : ℕ => (Matrix.of (fun i j : Fin n => b (i.val+j.val+h))).det
    let R := fun z : ℕ =>
      let n := 8*(z+1)
      H 4 (n-2)*Ring.inverse (H 0 n)
    R ((2048*k+588)*2^r+s)-R ((2048*k+524)*2^r+s)=64 := by
  obtain ⟨hp,hb,h0,hr⟩ := stern_diatomic_internal_stable_rows
  exact stern_diatomic_internal_moment_criterion hp hb h0
    DiatomicSlot.Pack.exchange_all hr k r s hs
