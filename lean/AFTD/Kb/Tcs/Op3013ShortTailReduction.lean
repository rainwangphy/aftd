import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013FullPathLongTailCover
import AFTD.Kb.Tcs.Op3013TwoPassGate
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013FiniteProgressModel
import AFTD.Kb.Tcs.Op3013ProgressCompositeObstructions
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013ProgressSafetyCover
import AFTD.Kb.Tcs.Op3013AlphabetSensitiveWidth
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.IsCompositeLanguage

/-!
# op_3013_short_tail_reduction

Topic: automata   Node: 25b7fb9ab232

Provenance: helper lemma. OP-3013, arXiv:2612.05989, Theorem 4.1 and Section 5. Reduction of the main statement to short suffixes using the two-pass construction.

A linear admissible cover of the prepared words with the full base-cover path property, positive D, label in [r,d] and d−r strictly smaller than n−d−1, uniformly for finite alphabets, implies the absolute linear intersection width bound for all composite finite languages.
-/

namespace GateWidth.Cycle
variable {α : Type}

def Narrow (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) :=
  Test f t n d (fun _ r _ => d-r < n-(d+1))

lemma internal {L : Language α} {n d C : ℕ} {f : ℕ → α → ℕ} {F : Set ℕ}
    (hi : myhill_nerode_index L = n+2) (hf : ∀ q a, q+1 ≤ f q a)
    (hF : ∀ i ∈ F, i ≤ n) (hn : n ∈ F)
    (hL : ∀ w, w ∈ L ↔ w.foldl f 0 ∈ F) (comp : is_composite_language L)
    (hd : d < n) (hr : d ∉ F)
    (small : ∀ t : α → ℕ, Forces f n d C (Narrow f t n d)) :
    language_width L ≤ 342*n+1+C := by
  classical
  obtain ⟨hs,_⟩ := op_3013_progress_composite_obstructions L f F n hL hf hn hF hi comp
  obtain ⟨B,hne,hcard,hB,hbad⟩ := op_3013_progress_base_cover f n F hf hn hF
  have hb : ∀ K ∈ B, K.IsRegular ∧ myhill_nerode_index K ≤ n+1 ∧ ∀ w ∈ L, w ∈ K :=
    fun K hk => ⟨(hB K hk).1,(hB K hk).2.1,fun w hw => (hB K hk).2.2 w ((hL w).mp hw)⟩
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

  have data := (small t).joint ((long_tail (op_3013_two_pass_gate f t n d hf) hf hd).joint
    ((no_cut f t n d hd hf).joint (large_label f t n d hd)))
  obtain ⟨G,hg,hG,hout⟩ := data
  refine (union_width L n hi B G hne hb ?_ ?_).trans (by omega)
  · intro K hk
    refine ⟨(hG K hk).1,(hG K hk).2.1,?_⟩
    intro w hw
    have hw' := (hL w).mp hw
    exact (hG K hk).2.2 w (hF _ hw') (fun e => hr (e ▸ hw'))
  intro w hw hp
  obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
  obtain ⟨e,r,D,h,cut⟩ := prepare f t n d hd hf ht w hl ho
  by_contra! acc
  obtain ⟨short,long,zero,top⟩ := hout w acc
  by_cases h0 : D = 0
  · subst D
    exact zero e r h
  obtain ⟨hw',rt⟩ := cut.resolve_left h0
  have td := top e r D h hw'
  rcases lt_or_ge (d-r) (n-(d+1)) with a|a
  · exact short e r D h ho (by omega) hw' rt td.le a
  exact long e r D h ho (by omega) hw' rt td.le a

end GateWidth.Cycle

theorem op_3013_short_tail_reduction
    (C : ℕ) (small : ∀ {α : Type} [Finite α] (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ),
      d < n → (∀ q a, q+1 ≤ f q a) →
        GateWidth.Forces f n d (C*n) (GateWidth.Cycle.Narrow f t n d)) :
    ∃ A : ℝ, 0 < A ∧ ∀ (α : Type) [Finite α] (L : Language α),
      (L : Set (List α)).Finite → is_composite_language L →
      (language_width L : ℝ) ≤ A * (myhill_nerode_index L : ℝ) := by
  refine ⟨↑(343+C), by positivity, ?_⟩
  intro α _ L fin comp
  suffices language_width L ≤ (343+C)*myhill_nerode_index L by exact_mod_cast this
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
    refine (GateWidth.union_width L n hi B G hne hb ?_ ?_).trans ?_
    · exact fun K hk => ⟨(hG K hk).1,(hG K hk).2.1,fun w hw =>
        (hG K hk).2.2 w (hF _ ((hL w).mp hw))⟩
    · intro w hw hp
      obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
      exact hr w hl fun p h hpn => ho p p h hpn le_rfl (by omega)
    · rw [Nat.add_mul]; omega
  push Not at safe
  obtain ⟨d,hd,hr⟩ := safe
  refine (GateWidth.Cycle.internal hi hf hF hn hL comp hd hr (C:=C*n)
    (fun t => small f t n d hd hf)).trans ?_
  rw [Nat.add_mul,Nat.mul_add C]
  omega
