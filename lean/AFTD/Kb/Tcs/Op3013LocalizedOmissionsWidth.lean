import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013LinearMiddleTailCover
import AFTD.Kb.Tcs.Op3013FullPathLongTailCover
import AFTD.Kb.Tcs.Op3013TwoPassGate
import AFTD.Kb.Tcs.Op3013ProgressCompositeObstructions
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013AlphabetSensitiveWidth
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.IsCompositeLanguage

/-!
# op_3013_localized_omissions_width

Topic: automata   Node: 1d090eadec04

Provenance: original. Related work: OP-3013, arXiv:2612.05989 Theorem 4.1 and Section 5. This isolates a short interval of last missed steps in the progress representation. The general bound in that paper is O(N² log N).

There exists an absolute positive natural number A such that the following holds for every finite alphabet α and language L over α. Let n and d be natural numbers, let f be a function from pairs of a natural number and a letter to natural numbers, let F be a set of natural numbers and J a finite set of natural numbers. Assume the Myhill–Nerode index of L is n+2. For every natural q and every letter a require q+1 ≤ f(q,a). F contains n and all its elements are at most n. Membership in L is equivalent for every word to the left fold of f on the word from 0 belonging to F. Assume L is composite, d<n and d does not belong to F. For every letter a and natural z with 1≤z<d, if f(z−1,a) differs from z, all f(i,a) equal i+1 for z≤i<n, and 4(d−z)<n−(d+1), require z to belong to J. Then the language width of L is bounded by A times its Myhill–Nerode index plus the cardinality of J times (n−d).
-/

theorem op_3013_localized_omissions_width :
    ∃ A : ℕ, 0 < A ∧ ∀ {α : Type} [Finite α] (L : Language α) (n d : ℕ)
      (f : ℕ → α → ℕ) (F : Set ℕ) (J : Finset ℕ),
      myhill_nerode_index L = n+2 → (∀ q a, q+1 ≤ f q a) →
      (∀ i ∈ F, i ≤ n) → n ∈ F → (∀ w, w ∈ L ↔ w.foldl f 0 ∈ F) →
      is_composite_language L → d < n → d ∉ F →
      (∀ a z, 1 ≤ z → z < d → f (z-1) a ≠ z → (∀ i, z ≤ i → i < n → f i a = i+1) →
        4*(d-z) < n-(d+1) → z ∈ J) →
      language_width L ≤ A*myhill_nerode_index L + J.card*(n-d) := by
  obtain ⟨C,_,middle⟩ := op_3013_linear_middle_tail_cover
  refine ⟨C+343,by omega,?_⟩
  intro α _ L n d f F J hi hf hF hn hL comp hd hr loc
  rw [show n-d=n-(d+1)+1 by omega]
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

  let M := n-(d+1)
  have single (z : ℕ) (_ : z ∈ J) := GateWidth.noLate_force f t n d (min d z) z M hd (min_le_left d z) hf
  have data := ((middle f t n d hd hf).joint (GateWidth.Forces.allOf J _ _ single)).joint ((GateWidth.Cycle.long_tail (op_3013_two_pass_gate f t n d hf) hf hd).joint
    ((GateWidth.no_cut f t n d hd hf).joint (GateWidth.large_label f t n d hd)))
  obtain ⟨G,hg,hG,hout⟩ := data
  have bd : n+1+G.card ≤ (C+343)*myhill_nerode_index L + J.card*(M+1) := by
    rw [hi,Nat.add_mul,Nat.mul_add C]
    omega
  refine (GateWidth.union_width L n hi B G hne hb ?_ ?_).trans (le_trans (by omega : B.card+G.card ≤ n+1+G.card) bd)
  · intro K hk
    refine ⟨(hG K hk).1,(hG K hk).2.1,?_⟩
    intro w hw
    have hw' := (hL w).mp hw
    exact (hG K hk).2.2 w (hF _ hw') (fun e => hr (e ▸ hw'))
  intro w hw hp
  obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
  obtain ⟨e,r,D,h,cut⟩ := GateWidth.prepare f t n d hd hf ht w hl ho
  by_contra! acc
  obtain ⟨short,long,zero,top⟩ := hout w acc
  by_cases h0 : D = 0
  · subst D
    exact zero e r h
  obtain ⟨hw',rt⟩ := cut.resolve_left h0
  have td := top e r D h hw'
  rcases lt_or_ge (d-r) (n-(d+1)) with a|a
  · by_cases band : n-(d+1) ≤ 4*(d-r)
    · exact short.1 e r D h ho (by omega) hw' rt td.le ⟨a,band⟩
    let T := t w[n+D]
    obtain ⟨tp,tn,miss,unit⟩ := ht w[n+D]
    have mem : T ∈ J := loc w[n+D] T tp td miss unit (by unfold T; omega)
    have nl := short.2 T mem
    rw [min_eq_right (show T ≤ d from td.le)] at nl
    have eq := h.eqn
    unfold M T at nl
    obtain ⟨p,_,_,pt,late,early,_⟩ := nl e r D (n+D) h rt hw' (by omega) le_rfl
      (by omega) (by omega) (by omega)
    omega
  exact long e r D h ho (by omega) hw' rt td.le a
