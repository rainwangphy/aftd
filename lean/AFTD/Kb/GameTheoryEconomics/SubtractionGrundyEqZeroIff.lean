import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionGrundy
import AFTD.Kb.GameTheoryEconomics.NatMexSetNeOfMem
import AFTD.Kb.GameTheoryEconomics.NatMexSet
import AFTD.Kb.GameTheoryEconomics.NatMexSetEqZeroOfNotMem

/-!
# subtraction_grundy_eq_zero_iff

Topic: combinatorial_games   Node: 47c6bd3201c3

Provenance: helper lemma. arXiv:2612.36820, Section 1 (equation (1))

For any finite subtraction set S ⊆ ℕ and position n ∈ ℕ, the Sprague-Grundy value subtraction_grundy S n is 0 if and only if for every positive s ∈ S with s ≤ n, subtraction_grundy S (n - s) ≠ 0.
-/

/-- A position n has Grundy value 0 in a finite subtraction game if and only if all reachable positions have non-zero Grundy values. -/
theorem subtraction_grundy_eq_zero_iff (S : Set ℕ) (hS : S.Finite) (n : ℕ) :
    subtraction_grundy S n = 0 ↔ ∀ s ∈ S, 0 < s → s ≤ n → subtraction_grundy S (n - s) ≠ 0 := by
  have hdef : subtraction_grundy S n = nat_mex_set {k | ∃ s ∈ S, ∃ (_ : 0 < s) (_ : s ≤ n), k = subtraction_grundy S (n - s)} := by
    rw [subtraction_grundy, WellFounded.fix_eq]
  rw [hdef]
  have hfin : {k | ∃ s ∈ S, ∃ (_ : 0 < s) (_ : s ≤ n), k = subtraction_grundy S (n - s)}.Finite := by
    apply (hS.image (fun s => subtraction_grundy S (n - s))).subset
    rintro k ⟨s, hs, _, _, rfl⟩
    exact Set.mem_image_of_mem _ hs
  constructor
  · intro h s hs hs_pos hs_le hzero
    have hmem : (0 : ℕ) ∈ {k | ∃ s ∈ S, ∃ (_ : 0 < s) (_ : s ≤ n), k = subtraction_grundy S (n - s)} :=
      ⟨s, hs, hs_pos, hs_le, hzero.symm⟩
    exact nat_mex_set_ne_of_mem hfin hmem h
  · intro h
    apply nat_mex_set_eq_zero_of_not_mem
    rintro ⟨s, hs, hs_pos, hs_le, hk⟩
    exact h s hs hs_pos hs_le hk.symm
