import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013ShortTailReduction
import AFTD.Kb.Tcs.Op3013LinearMiddleTailCover
import AFTD.Kb.Tcs.Op3013LargeExcessCover
import AFTD.Kb.Tcs.Op3013FullPathLongTailCover
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.Op3013TwoPassGate

/-!
# op_3013_bounded_excess_reduction

Topic: automata   Node: 8a1ea5fe9a92

Provenance: helper lemma. OP-3013, arXiv:2612.05989 Section 5. Step for the general upper bound in the campaign blueprint and small.md, after the large-excess cover.

An absolute linear cost in n for the Cycle.Test on all finite alphabets, advancing natural counters and natural letter labels, restricted to 4(d−r)<M and e<M+floor(M/4) with M=n−(d+1), suffices for a uniform linear upper bound on intersection width in the index of composite finite languages.
-/

theorem op_3013_bounded_excess_reduction
    (C : ℕ) (bounded : ∀ {α : Type} [Finite α] (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ),
      d < n → (∀ q a, q+1 ≤ f q a) →
      GateWidth.Forces f n d (C*n) (GateWidth.Cycle.Test f t n d
        (fun e r _ => 4*(d-r) < n-(d+1) ∧ e < n-(d+1)+(n-(d+1))/4))) :
    ∃ A : ℝ, 0 < A ∧ ∀ (α : Type) [Finite α] (L : Language α),
      (L : Set (List α)).Finite → is_composite_language L →
      (language_width L : ℝ) ≤ A * (myhill_nerode_index L : ℝ) := by
  obtain ⟨K, _, hK⟩ := op_3013_linear_middle_tail_cover
  apply op_3013_short_tail_reduction (K + 7 + C)
  intro α _ f t n d hd hf
  have h1 := hK f t n d hd hf
  have h2 := op_3013_large_excess_cover f t n d ((n - (d + 1)) / 4) hd (Nat.div_le_self _ 4) hf
  have h3 := bounded f t n d hd hf
  have hj := GateWidth.Forces.joint (GateWidth.Forces.joint h1 h2) h3
  apply GateWidth.Forces.mono hj
  · exact le_of_eq (by ring)
  · intro w hw
    rcases hw with ⟨⟨hw1, hw2⟩, hw3⟩
    intro e r D hready hprep hD hw_len hr ht h_tail
    rcases le_or_gt (n - (d + 1)) (4 * (d - r)) with hcase | hcase
    · exact hw1 e r D hready hprep hD hw_len hr ht ⟨h_tail, hcase⟩
    · rcases le_or_gt (n - (d + 1) + (n - (d + 1)) / 4) e with he | he
      · have hle : d - r ≤ (n - (d + 1)) / 4 := by omega
        exact hw2 e r D hready hprep hD hw_len hr ht ⟨h_tail, hle, he⟩
      · exact hw3 e r D hready hprep hD hw_len hr ht ⟨hcase, he⟩
