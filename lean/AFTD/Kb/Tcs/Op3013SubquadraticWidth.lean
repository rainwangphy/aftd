import AFTD.Prelude
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013FiniteProgressModel
import AFTD.Kb.Tcs.Op3013ProgressCompositeObstructions
import AFTD.Kb.Tcs.Op3013ProgressSafetyCover
import AFTD.Kb.Tcs.Op3013AlphabetSensitiveWidth
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013DyadicWidthArithmetic

/-!
# op_3013_subquadratic_width

Topic: automata   Node: bcde9d499375

Provenance: original. Related work: OP-3013, arXiv:2612.05989 Theorem 4.1, Section 5 and Appendix D.1.2. The paper gives a bound of order N squared times log N.

Let α be a finite type and L a finite composite language over α with index N. For every positive natural number u with N ≤ u squared, the width of L is at most 32 times the cube of u times the cube of the number of binary digits of N.
-/

theorem op_3013_subquadratic_width {α : Type} [Finite α] (L : Language α)
    (fin : (L : Set (List α)).Finite) (comp : is_composite_language L)
    (u : ℕ) (hu : 1 ≤ u) (hnU : myhill_nerode_index L ≤ u^2) :
    language_width L ≤ 32*u^3*(Nat.log 2 (myhill_nerode_index L)+1)^3 := by
  classical
  obtain ⟨n,f,F,hi,hf,hF,hn,hL⟩ := op_3013_finite_progress_model L fin comp
  obtain ⟨hs,hc⟩ := op_3013_progress_composite_obstructions L f F n hL hf hn hF hi comp
  rw [hi] at hnU ⊢
  obtain ⟨B,hne,hcard,hB,hbad⟩ := op_3013_progress_base_cover f n F hf hn hF
  have hb : ∀ K ∈ B, K.IsRegular ∧ myhill_nerode_index K ≤ n+1 ∧ ∀ w ∈ L, w ∈ K :=
    fun K hk => ⟨(hB K hk).1,(hB K hk).2.1,fun w hw => (hB K hk).2.2 w ((hL w).mp hw)⟩
  by_cases safe : ∀ i < n, i ∈ F
  · obtain ⟨i,hni,cut⟩ := hc safe
    obtain ⟨G,hg,hG,hr⟩ := op_3013_progress_safety_cover f n i hf hni cut
    obtain ⟨C,hC,_⟩ := op_3013_dyadic_width_arithmetic n n u le_rfl hu hnU
    refine (GateWidth.union_width L n hi B G hne hb ?_ ?_).trans
      (le_trans (Nat.add_le_add hcard ?_) hC)
    · exact fun K hk => ⟨(hG K hk).1,(hG K hk).2.1,fun w hw =>
        (hG K hk).2.2 w (hF _ ((hL w).mp hw))⟩
    · intro w hw hp
      obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
      exact hr w hl fun p h hpn => ho p p h hpn le_rfl (by omega)
    · omega
  · push Not at safe
    obtain ⟨d,hd,hr⟩ := safe
    obtain ⟨G,hg,hG,hout⟩ := op_3013_jump_residual_cover f n d u hd hu hnU hf hs
    refine (GateWidth.union_width L n hi B G hne hb ?_ ?_).trans
      ((Nat.add_le_add_right hcard _).trans hg)
    · intro K hk
      refine ⟨(hG K hk).1,(hG K hk).2.1,?_⟩
      intro w hw
      have hw' := (hL w).mp hw
      exact (hG K hk).2.2 w (hF _ hw') (fun e => hr (e ▸ hw'))
    · intro w hw hp
      obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
      exact hout w hl ho
