import AFTD.Prelude
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.IsLanguageDecomposition
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# op_3013_composite_language_width_ge_two

Topic: automata   Node: 7b2dca656bb5

Provenance: helper lemma. arXiv:2612.05989 Definition 1

If L is a composite regular language, then the width of L is at least 2.
-/

/-- A composite regular language cannot be decomposed into fewer than two languages. -/
theorem op_3013_composite_language_width_ge_two {α : Type*} {L : Language α} (hL : is_composite_language L) : 2 ≤ language_width L := by
  unfold language_width
  obtain ⟨_, S₀, hS₀⟩ := hL
  have hne : Set.Nonempty {t | ∃ S, S.card = t ∧ is_language_decomposition L S} :=
    ⟨S₀.card, S₀, rfl, hS₀⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨S, hcard, hdec⟩ := hmem
  have hne0 : sInf {t | ∃ S, S.card = t ∧ is_language_decomposition L S} ≠ 0 := by
    intro h
    have hS0 : S.card = 0 := by omega
    have hSempty : S = ∅ := Finset.card_eq_zero.mp hS0
    exact hdec.1.ne_empty hSempty
  have hne1 : sInf {t | ∃ S, S.card = t ∧ is_language_decomposition L S} ≠ 1 := by
    intro h
    have hS1 : S.card = 1 := by omega
    obtain ⟨L₁, hS⟩ := Finset.card_eq_one.mp hS1
    rw [hS] at hdec
    obtain ⟨-, hidx⟩ := hdec.2.1 L₁ (Finset.mem_singleton_self L₁)
    have hLeq : L₁ = L := Language.ext fun x => by
      simpa using (hdec.2.2 x).symm
    rw [hLeq] at hidx
    exact lt_irrefl _ hidx
  omega
