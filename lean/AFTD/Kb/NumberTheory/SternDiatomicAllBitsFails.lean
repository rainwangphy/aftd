import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicThreeBitRule
import AFTD.Kb.NumberTheory.SternDiatomicQuarterSecondBit
import AFTD.Kb.NumberTheory.SternDiatomicQuarterGapTest
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts

/-!
# stern_diatomic_all_bits_fails

Topic: elementary_number_theory   Node: 388bccefed0c

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1. Test of an internal candidate digit formula, experiment 69246.

It is false that for every k and every list pair u,v satisfying DiatomicPair.Pair at k, the sum of DiatomicQuarter.residue v and DiatomicPhase.bit u v is congruent modulo sixteen to eight times the sum of k+1 and the sum of all binary digits of k+1.
-/

theorem stern_diatomic_all_bits_fails :
    ¬ ∀ (k : ℕ) (u v : List ℕ), DiatomicPair.Pair k u v →
      (16:ℤ) ∣ DiatomicQuarter.residue v+ DiatomicPhase.bit u v -
        8*((k:ℤ)+1+↑(Nat.digits 2 (k+1)).sum) := by
  intro h
  obtain ⟨u,v,p,t⟩:=DiatomicDigits.attain 16
  have x:=DiatomicDigits.result t
  rw [DiatomicDigits.trailing 0 16 8 rfl] at x
  have y:=h 16 u v p
  rw [show (Nat.digits 2 (16+1)).sum=2 by decide +kernel] at y
  omega
