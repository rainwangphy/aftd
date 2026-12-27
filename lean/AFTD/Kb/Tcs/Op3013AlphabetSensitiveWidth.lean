import AFTD.Prelude
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.IsLanguageDecomposition
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013FiniteProgressModel
import AFTD.Kb.Tcs.Op3013ProgressCompositeObstructions
import AFTD.Kb.Tcs.Op3013ProgressSafetyCover
import AFTD.Kb.Tcs.Op3013SparseWaitResidualCover
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.LanguageMemSingleton

/-!
# op_3013_alphabet_sensitive_width

Topic: automata   Node: e1b3cfdaa330

Provenance: original. Related work: OP-3013, arXiv:2612.05989 Theorem 4.1, Section 5 and Appendix D.1. The known upper bound for finite composite languages is quadratic times logarithmic in the index.

For every finite type α and every language L over α whose set of words is finite and which is composite, write N for the index of L. Then the language width of L is at most the minimum of N minus one plus the natural number quotient of N squared by four, and the product of the cardinality of α plus one with N.
-/

namespace GateWidth

lemma union_width {α : Type} (L : Language α) (n : ℕ) (hi : myhill_nerode_index L = n+2)
    (B G : Finset (Language α)) (hne : B.Nonempty)
    (hb : ∀ K ∈ B, K.IsRegular ∧ myhill_nerode_index K ≤ n+1 ∧ ∀ w ∈ L, w ∈ K)
    (hg : ∀ K ∈ G, K.IsRegular ∧ myhill_nerode_index K ≤ n+1 ∧ ∀ w ∈ L, w ∈ K)
    (rej : ∀ w : List α, w ∉ L → (∀ K ∈ B, w ∈ K) → ∃ K ∈ G, w ∉ K) :
    language_width L ≤ B.card+G.card := by
  classical
  have both : ∀ K ∈ B ∪ G, K.IsRegular ∧ myhill_nerode_index K ≤ n+1 ∧ ∀ w ∈ L, w ∈ K := by
    intro K h
    exact (Finset.mem_union.mp h).elim (hb K) (hg K)
  have dec : is_language_decomposition L (B ∪ G) := by
    refine ⟨hne.mono Finset.subset_union_left,?_,?_⟩
    · intro K hk
      obtain ⟨reg,b,_⟩ := both K hk
      exact ⟨reg,by omega⟩
    · intro w
      constructor
      · exact fun hw K hk => (both K hk).2.2 w hw
      · intro ha
        by_contra no
        obtain ⟨K,hk,h⟩ := rej w no (fun K hk => ha K (Finset.mem_union_left _ hk))
        exact h (ha K (Finset.mem_union_right _ hk))
  apply le_trans _ (Finset.card_union_le B G)
  exact Nat.sInf_le ⟨_,rfl,dec⟩

lemma arithmetic (n d k : ℕ) (hd : d ≤ n) (hk : 1 ≤ k) :
    n+1+(d+1+min k (d+1)*(n-d)) ≤
      min (n+2-1+(n+2)^2/4) ((k+1)*(n+2)) := by
  have he : n = d + (n-d) := by omega
  have h1 := Nat.mul_le_mul_right (n-d) (min_le_right k (d+1))
  have h2 := Nat.mul_le_mul_right (n-d) (min_le_left k (d+1))
  have h3 := Nat.mul_le_mul_right d hk
  generalize n-d=z at *
  rw [he]
  refine le_min ?_ ?_
  · have ht : d+1+min k (d+1)*z ≤ (d+z+2)^2/4 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
      have hh : 2*d*z ≤ d*d+z*z := by
        rcases le_total d z with heq|heq
        · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le heq
          nlinarith
        · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le heq
          nlinarith
      nlinarith
    omega
  · nlinarith

end GateWidth

theorem op_3013_alphabet_sensitive_width {α : Type} [Finite α] (L : Language α)
    (fin : (L : Set (List α)).Finite) (comp : is_composite_language L) :
    language_width L ≤ min (myhill_nerode_index L - 1 + myhill_nerode_index L ^ 2 / 4)
      ((Nat.card α + 1) * myhill_nerode_index L) := by
  classical
  obtain ⟨n,f,F,hi,hf,hF,hn,hL⟩ := op_3013_finite_progress_model L fin comp
  obtain ⟨hs,hc⟩ := op_3013_progress_composite_obstructions L f F n hL hf hn hF hi comp
  have hak : 1 ≤ Nat.card α := by
    cases isEmpty_or_nonempty α with
    | inr h => exact Nat.card_pos
    | inl h =>
      have sub : Set.range L.leftQuotient ⊆ {L} := by
        rintro _ ⟨w,rfl⟩
        cases w with
        | nil => exact Set.mem_singleton _
        | cons a _ => exact isEmptyElim a
      have small := Set.ncard_le_ncard sub (Set.finite_singleton _)
      unfold myhill_nerode_index at hi
      rw [Nat.card_coe_set_eq] at hi
      rw [Set.ncard_singleton] at small
      omega
  rw [hi]
  obtain ⟨B,hne,hcard,hB,hbad⟩ := op_3013_progress_base_cover f n F hf hn hF
  have hb : ∀ K ∈ B, K.IsRegular ∧ myhill_nerode_index K ≤ n+1 ∧ ∀ w ∈ L, w ∈ K :=
    fun K hk => ⟨(hB K hk).1,(hB K hk).2.1,fun w hw => (hB K hk).2.2 w ((hL w).mp hw)⟩
  by_cases safe : ∀ i < n, i ∈ F
  · obtain ⟨i,hni,cut⟩ := hc safe
    obtain ⟨G,hg,hG,hr⟩ := op_3013_progress_safety_cover f n i hf hni cut
    refine (GateWidth.union_width L n hi B G hne hb ?_ ?_).trans
      ((Nat.add_le_add hcard ?_).trans (GateWidth.arithmetic n n _ le_rfl hak))
    · exact fun K hk => ⟨(hG K hk).1,(hG K hk).2.1,fun w hw =>
        (hG K hk).2.2 w (hF _ ((hL w).mp hw))⟩
    · intro w hw hp
      obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
      exact hr w hl fun p h hpn => ho p p h hpn le_rfl (by omega)
    · omega
  · push Not at safe
    obtain ⟨d,hd,hr⟩ := safe
    obtain ⟨G,hg,hG,hout⟩ := op_3013_sparse_wait_residual_cover f n d hd hf hs
    refine (GateWidth.union_width L n hi B G hne hb ?_ ?_).trans
      ((Nat.add_le_add hcard hg).trans (GateWidth.arithmetic n d _ hd.le hak))
    · intro K hk
      refine ⟨(hG K hk).1,(hG K hk).2.1,?_⟩
      intro w hw
      have hw' := (hL w).mp hw
      exact (hG K hk).2.2 w (hF _ hw') (fun e => hr (e ▸ hw'))
    · intro w hw hp
      obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
      exact hout w hl ho
