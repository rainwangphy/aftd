import AFTD.Prelude
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013FiniteProgressModel
import AFTD.Kb.Tcs.Op3013ProgressCompositeObstructions
import AFTD.Kb.Tcs.Op3013ProgressSafetyCover
import AFTD.Kb.Tcs.Op3013AlphabetSensitiveWidth
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013CalibratedResidual

/-!
# op_3013_logarithmic_width

Topic: automata   Node: 42566950720a

Provenance: original. Related work: OP-3013, arXiv:2612.05989, Theorem 4.1 and Section 5. The paper gives an O(N² log N) upper bound for finite languages and a linear lower bound. This estimate uses phase calibration to save one more logarithm compared with op_3013_two_scale_width.

For every finite alphabet and every finite composite language L over it, the intersection width of L is at most 1000000100000001 times its Myhill–Nerode index N times the sum of one and the floor of the base-two logarithm of N.
-/

namespace GateWidth
lemma phase_budget (n : ℕ) :
    n+1 + 1000000100000000*n*(Nat.log 2 n+1) ≤
      1000000100000001*(n+2)*(Nat.log 2 (n+2)+1) := by
  have hlog : Nat.log 2 n+1 ≤ Nat.log 2 (n+2)+1 :=
    Nat.succ_le_succ (Nat.log_mono_right (by omega))
  have one : 1 ≤ (Nat.log 2 (n+2)+1) := Nat.succ_pos _
  calc
    _ ≤ (n+2)*(Nat.log 2 (n+2)+1) +
        1000000100000000*(n+2)*(Nat.log 2 (n+2)+1) :=
      Nat.add_le_add (by simpa using Nat.mul_le_mul (by omega : n+1 ≤ n+2) one)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hlog)
    _ = _ := by ring

end GateWidth

theorem op_3013_logarithmic_width {α : Type} [Finite α] (L : Language α)
    (fin : (L : Set (List α)).Finite) (comp : is_composite_language L) :
    language_width L ≤ 1000000100000001 * myhill_nerode_index L *
      (Nat.log 2 (myhill_nerode_index L)+1) := by
  classical
  obtain ⟨n,f,F,hi,hf,hF,hn,hL⟩ := op_3013_finite_progress_model L fin comp
  obtain ⟨hs,hc⟩ := op_3013_progress_composite_obstructions L f F n hL hf hn hF hi comp
  rw [hi]
  obtain ⟨B,hne,hcard,hB,hbad⟩ := op_3013_progress_base_cover f n F hf hn hF
  have hb : ∀ K ∈ B, K.IsRegular ∧ myhill_nerode_index K ≤ n+1 ∧ ∀ w ∈ L, w ∈ K :=
    fun K hk => ⟨(hB K hk).1,(hB K hk).2.1,fun w hw => (hB K hk).2.2 w ((hL w).mp hw)⟩
  by_cases safe : ∀ i < n, i ∈ F
  · obtain ⟨i,hni,cut⟩ := hc safe
    obtain ⟨G,hg,hG,hr⟩ := op_3013_progress_safety_cover f n i hf hni cut
    refine (GateWidth.union_width L n hi B G hne hb ?_ ?_).trans
      ((Nat.add_le_add hcard ?_).trans (GateWidth.phase_budget n))
    · exact fun K hk => ⟨(hG K hk).1,(hG K hk).2.1,fun w hw =>
        (hG K hk).2.2 w (hF _ ((hL w).mp hw))⟩
    · intro w hw hp
      obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
      exact hr w hl fun p h hpn => ho p p h hpn le_rfl (by omega)
    · have hp : 1 ≤ (Nat.log 2 n+1) := Nat.succ_pos _
      exact hg.trans (le_trans (by omega : n ≤ 1000000100000000*n) (by simpa using Nat.mul_le_mul_left (1000000100000000*n) hp))
  · push Not at safe
    obtain ⟨d,hd,hr⟩ := safe
    have ex (a : α) : ∃ t, 1 ≤ t ∧ t ≤ n ∧ f (t-1) a ≠ t ∧
        ∀ i, t ≤ i → i < n → f i a = i+1 := by
      let U := (Finset.range n).filter fun i => f i a ≠ i+1
      obtain ⟨i,hi,hs⟩ := hs a
      have hU : U.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hs⟩⟩
      let m := U.max' hU
      have hm : m ∈ U := Finset.max'_mem U hU
      obtain ⟨ht,hn⟩ := Finset.mem_filter.mp hm
      have := Finset.mem_range.mp ht
      refine ⟨m+1,by omega,by omega,by simpa using hn,?_⟩
      intro k hk hkn
      by_contra ne
      have : k ≤ m := Finset.le_max' U k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn,ne⟩)
      omega
    choose t ht using ex
    obtain ⟨G,hg,hG,hout⟩ := op_3013_calibrated_residual f t n d hd hf
    refine (GateWidth.union_width L n hi B G hne hb ?_ ?_).trans
      ((Nat.add_le_add hcard hg).trans (GateWidth.phase_budget n))
    · intro K hk
      refine ⟨(hG K hk).1,(hG K hk).2.1,?_⟩
      intro w hw
      have hw' := (hL w).mp hw
      exact (hG K hk).2.2 w (hF _ hw') (fun e => hr (e ▸ hw'))
    · intro w hw hp
      obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
      obtain ⟨e,r,D,h,cut⟩ := GateWidth.prepare f t n d hd hf ht w hl ho
      exact hout w e r D h cut
