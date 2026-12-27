import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013SharedSmallTailCover
import AFTD.Kb.Tcs.Op3013LinearMiddleTailCover
import AFTD.Kb.Tcs.Op3013ShortTailReduction
import AFTD.Kb.Tcs.Op3013FiniteProgressModel
import AFTD.Kb.Tcs.Op3013ProgressCompositeObstructions
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013ProgressSafetyCover
import AFTD.Kb.Tcs.Op3013AlphabetSensitiveWidth
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.Op3013FullPathLongTailCover
import AFTD.Kb.Tcs.Op3013TwoPassGate
import AFTD.Kb.Tcs.Op3013JumpResidualCover

/-!
# op_3013_double_logarithmic_width

Topic: automata   Node: 6a7417253152

Provenance: original. Related work: OP-3013, arXiv:2612.05989 §§4.1–4.2 and 5, improving the quadratic-logarithmic estimate there and the earlier op_3013_logarithmic_width here. See sharing.md for the shared comparisons.

There is an absolute positive integer A such that every composite finite language over any finite alphabet has intersection width at most A N (1+floor(log₂(1+floor(log₂ N)))), where N is its Myhill–Nerode index.
-/

theorem op_3013_double_logarithmic_width :
    ∃ A : ℕ, 0 < A ∧ ∀ {α : Type} [Finite α] (L : Language α),
      (L : Set (List α)).Finite → is_composite_language L →
      language_width L ≤ A * myhill_nerode_index L *
        (Nat.log 2 (Nat.log 2 (myhill_nerode_index L)+1)+1) := by
  classical
  obtain ⟨K,_,middle⟩ := op_3013_linear_middle_tail_cover
  let B := 100000000000000000000000000
  refine ⟨343+K+B, by omega, ?_⟩
  intro α _ L fin comp
  obtain ⟨n,f,F,hi,hf,hF,hn,hL⟩ := op_3013_finite_progress_model L fin comp
  rw [hi]
  let p := Nat.log 2 (Nat.log 2 (n+2)+1)+1
  have one : 1 ≤ p := Nat.succ_pos _
  have base : 343*n+1+K*n+B*p*n ≤ (343+K+B)*(n+2)*p := by
    have lb : (343+K)*(n+2) ≤ (343+K)*(n+2)*p :=
      le_mul_of_one_le_right (Nat.zero_le _) one
    calc
      _ ≤ (343+K)*(n+2)*p+B*p*(n+2) := by
        have bp := Nat.mul_le_mul_left (B*p) (show n ≤ n+2 by omega)
        ring_nf at lb bp ⊢
        omega
      _ = _ := by ring
  by_cases safe : ∀ i < n, i ∈ F
  · obtain ⟨_,hc⟩ := op_3013_progress_composite_obstructions L f F n hL hf hn hF hi comp
    obtain ⟨B',hne,hcard,hB,hbad⟩ := op_3013_progress_base_cover f n F hf hn hF
    obtain ⟨i,hni,cut⟩ := hc safe
    obtain ⟨G,hg,hG,hr⟩ := op_3013_progress_safety_cover f n i hf hni cut
    refine (GateWidth.union_width L n hi B' G hne ?_ ?_ ?_).trans (le_trans ?_ base)
    · exact fun K hk => ⟨(hB K hk).1,(hB K hk).2.1,fun w hw =>
        (hB K hk).2.2 w ((hL w).mp hw)⟩
    · exact fun K hk => ⟨(hG K hk).1,(hG K hk).2.1,fun w hw =>
        (hG K hk).2.2 w (hF _ ((hL w).mp hw))⟩
    · intro w hw hp
      obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
      exact hr w hl fun p h hpn => ho p p h hpn le_rfl (by omega)
    · omega
  push Not at safe
  obtain ⟨d,hd,hr⟩ := safe
  have small (t : α → ℕ) :
      GateWidth.Forces f n d (K*n+B*p*n) (GateWidth.Cycle.Narrow f t n d) := by
    have lo := op_3013_shared_small_tail_cover f t n d hd hf
    refine ((middle f t n d hd hf).joint lo).mono ?_ ?_
    · apply Nat.add_le_add_left
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      exact Nat.succ_le_succ (Nat.log_mono_right
        (Nat.succ_le_succ (Nat.log_mono_right (by omega : n-(d+1) ≤ n+2))))
    rintro w ⟨a,b⟩ e r D ready ok pos hw rt td short
    rcases le_or_gt (n-(d+1)) (4*(d-r)) with h|h
    · exact a e r D ready ok pos hw rt td ⟨short,h⟩
    exact b e r D ready ok pos hw rt td h
  refine (GateWidth.Cycle.internal hi hf hF hn hL comp hd hr small).trans (le_trans ?_ base)
  omega
