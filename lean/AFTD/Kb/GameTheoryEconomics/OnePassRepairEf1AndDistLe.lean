import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OnePassRepair
import AFTD.Kb.GameTheoryEconomics.IsLexicographicValuation
import AFTD.Kb.GameTheoryEconomics.IsEf1Goods
import AFTD.Kb.GameTheoryEconomics.AllocationDist
import AFTD.Kb.GameTheoryEconomics.OnePassRepairAllocationDistLe
import AFTD.Kb.GameTheoryEconomics.LexicographicValuationSumLt
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.Tcs.G

/-!
# one_pass_repair_ef1_and_dist_le

Topic: fair_division   Node: 2a69d8259dac

Provenance: formalization of a published result. Source: arXiv:2612.18859 Proposition 5.3

For any allocation A of m goods among n agents, any additive lexicographic valuation profile v, and any duplicate-free list `order` containing every agent, the allocation returned by `one_pass_repair A v order` is EF1 for goods under v and satisfies `allocation_dist A (one_pass_repair A v order) ≤ min n m`.
-/

open Classical in
private noncomputable def one_pass_repair_ef1_and_dist_le_step {m n : ℕ}
    (v : Fin n → Fin m → ℝ) (state : Finset (Fin m) × (Fin m → Fin n))
    (i : Fin n) : Finset (Fin m) × (Fin m → Fin n) :=
  let (rem, cur) := state
  if h : rem.Nonempty then
    let g := Classical.choose (show ∃ g ∈ rem, ∀ h ∈ rem, v i h ≤ v i g from
      Finset.exists_max_image rem (v i) h)
    (rem.erase g, fun x => if x = g then i else cur x)
  else
    (rem, cur)

private lemma one_pass_repair_ef1_and_dist_le_eq_foldl {m n : ℕ}
    (A : Fin m → Fin n) (v : Fin n → Fin m → ℝ) (order : List (Fin n)) :
    one_pass_repair A v order =
      (order.foldl (one_pass_repair_ef1_and_dist_le_step v) (Finset.univ, A)).2 := by
  rfl

private lemma one_pass_repair_ef1_and_dist_le_step_rem_subset {m n : ℕ}
    (v : Fin n → Fin m → ℝ) (s : Finset (Fin m) × (Fin m → Fin n)) (i : Fin n) :
    (one_pass_repair_ef1_and_dist_le_step v s i).1 ⊆ s.1 := by
  rcases s with ⟨rem, cur⟩
  dsimp [one_pass_repair_ef1_and_dist_le_step]
  by_cases h : rem.Nonempty
  · simp only [h, dif_pos]
    exact Finset.erase_subset _ _
  · simp [h]

private lemma one_pass_repair_ef1_and_dist_le_step_cur_of_not_mem {m n : ℕ}
    (v : Fin n → Fin m → ℝ) (s : Finset (Fin m) × (Fin m → Fin n)) (i : Fin n)
    (x : Fin m) (hx : x ∉ s.1) :
    (one_pass_repair_ef1_and_dist_le_step v s i).2 x = s.2 x := by
  rcases s with ⟨rem, cur⟩
  dsimp [one_pass_repair_ef1_and_dist_le_step]
  by_cases h : rem.Nonempty
  · simp only [h, dif_pos]
    have hs := Classical.choose_spec (show ∃ g ∈ rem, ∀ h ∈ rem, v i h ≤ v i g from
      Finset.exists_max_image rem (v i) h)
    have hxne : x ≠ Classical.choose (show ∃ g ∈ rem, ∀ h ∈ rem, v i h ≤ v i g from
      Finset.exists_max_image rem (v i) h) := by
      intro heq
      exact hx (heq.symm ▸ hs.1)
    simp [hxne]
  · simp [h]

private lemma one_pass_repair_ef1_and_dist_le_step_not_mem {m n : ℕ}
    (v : Fin n → Fin m → ℝ) (s : Finset (Fin m) × (Fin m → Fin n)) (i : Fin n)
    (x : Fin m) (hx : x ∉ s.1) :
    x ∉ (one_pass_repair_ef1_and_dist_le_step v s i).1 := by
  intro hmem
  exact hx (one_pass_repair_ef1_and_dist_le_step_rem_subset v s i hmem)

private lemma one_pass_repair_ef1_and_dist_le_fold_rem_subset {m n : ℕ}
    (v : Fin n → Fin m → ℝ) (s : Finset (Fin m) × (Fin m → Fin n)) (l : List (Fin n)) :
    (List.foldl (one_pass_repair_ef1_and_dist_le_step v) s l).1 ⊆ s.1 := by
  induction l generalizing s with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl]
    exact (ih (one_pass_repair_ef1_and_dist_le_step v s a)).trans
      (one_pass_repair_ef1_and_dist_le_step_rem_subset v s a)

private lemma one_pass_repair_ef1_and_dist_le_fold_cur_of_not_mem {m n : ℕ}
    (v : Fin n → Fin m → ℝ) (s : Finset (Fin m) × (Fin m → Fin n)) (l : List (Fin n))
    (x : Fin m) (hx : x ∉ s.1) :
    (List.foldl (one_pass_repair_ef1_and_dist_le_step v) s l).2 x = s.2 x := by
  induction l generalizing s with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl]
    have hx' : x ∉ (one_pass_repair_ef1_and_dist_le_step v s a).1 :=
      one_pass_repair_ef1_and_dist_le_step_not_mem v s a x hx
    have h1 := ih (one_pass_repair_ef1_and_dist_le_step v s a) hx'
    have h2 := one_pass_repair_ef1_and_dist_le_step_cur_of_not_mem v s a x hx
    exact h1.trans h2

private def one_pass_repair_ef1_and_dist_le_invariant {m n : ℕ}
    (A : Fin m → Fin n) (processed : List (Fin n))
    (s : Finset (Fin m) × (Fin m → Fin n)) : Prop :=
  (∀ x, x ∈ s.1 → s.2 x = A x) ∧
  (∀ x, x ∉ s.1 → s.2 x ∈ processed) ∧
  (∀ j : Fin n, (Finset.univ.filter (fun x : Fin m => x ∉ s.1 ∧ s.2 x = j)).card ≤ 1)

private lemma one_pass_repair_ef1_and_dist_le_step_invariant {m n : ℕ}
    (A : Fin m → Fin n) (v : Fin n → Fin m → ℝ)
    (processed : List (Fin n)) (s : Finset (Fin m) × (Fin m → Fin n)) (i : Fin n)
    (hinv : one_pass_repair_ef1_and_dist_le_invariant A processed s)
    (hi : i ∉ processed) :
    one_pass_repair_ef1_and_dist_le_invariant A (processed ++ [i])
      (one_pass_repair_ef1_and_dist_le_step v s i) := by
  rcases s with ⟨rem, cur⟩
  obtain ⟨h1, h2, h3⟩ := hinv
  dsimp only at h1 h2 h3
  dsimp only [one_pass_repair_ef1_and_dist_le_step]
  by_cases hne : rem.Nonempty
  · simp only [hne, dif_pos]
    set g := Classical.choose (show ∃ g ∈ rem, ∀ h ∈ rem, v i h ≤ v i g from
      Finset.exists_max_image rem (v i) hne) with hgdef
    have hgspec := Classical.choose_spec (show ∃ g ∈ rem, ∀ h ∈ rem, v i h ≤ v i g from
      Finset.exists_max_image rem (v i) hne)
    have hgmem : g ∈ rem := hgspec.1
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      dsimp only
      have hxne : x ≠ g := (Finset.mem_erase.mp hx).1
      have hxrem : x ∈ rem := (Finset.mem_erase.mp hx).2
      rw [if_neg hxne]
      exact h1 x hxrem
    · intro x hx
      dsimp only
      by_cases hxg : x = g
      · subst x
        simp
      · rw [if_neg hxg]
        have hxold : x ∉ rem := by
          intro hxr
          exact hx (by simp [hxg, hxr])
        exact List.mem_append.mpr (Or.inl (h2 x hxold))
    · intro j
      by_cases hji : j = i
      · subst j
        have hfilter :
            Finset.univ.filter (fun x : Fin m => x ∉ rem.erase g ∧
              (fun x => if x = g then i else cur x) x = i) = {g} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro ⟨hxout, hxowner⟩
            by_cases hxg : x = g
            · exact hxg
            · simp only [hxg, if_false] at hxowner
              have hxnotrem : x ∉ rem := by
                intro hxr
                exact hxout (by simp [hxg, hxr])
              have : cur x ∈ processed := h2 x hxnotrem
              exact False.elim (hi (hxowner ▸ this))
          · intro hxg
            subst x
            refine ⟨?_, ?_⟩
            · simp
            · simp
        rw [hfilter]
        simp
      · have hfilter :
            Finset.univ.filter (fun x : Fin m => x ∉ rem.erase g ∧
              (fun x => if x = g then i else cur x) x = j) =
            Finset.univ.filter (fun x : Fin m => x ∉ rem ∧ cur x = j) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hxout, hxowner⟩
            by_cases hxg : x = g
            · subst x
              simp at hxowner
              exact False.elim (hji hxowner.symm)
            · simp only [hxg, if_false] at hxowner
              have hxnotrem : x ∉ rem := by
                intro hxr
                exact hxout (by simp [hxg, hxr])
              exact ⟨hxnotrem, hxowner⟩
          · intro ⟨hxnotrem, hxowner⟩
            have hxg : x ≠ g := by
              intro hxg
              exact hxnotrem (hxg ▸ hgmem)
            refine ⟨?_, ?_⟩
            · intro hxmem
              exact hxnotrem (Finset.mem_of_mem_erase hxmem)
            · simp [hxg, hxowner]
        rw [hfilter]
        exact h3 j
  · simp only [hne, dif_neg, not_false_eq_true]
    refine ⟨h1, ?_, h3⟩
    · intro x hx
      dsimp only
      exact List.mem_append.mpr (Or.inl (h2 x hx))

private lemma one_pass_repair_ef1_and_dist_le_fold_invariant {m n : ℕ}
    (A : Fin m → Fin n) (v : Fin n → Fin m → ℝ)
    (l processed : List (Fin n)) (s : Finset (Fin m) × (Fin m → Fin n))
    (hinv : one_pass_repair_ef1_and_dist_le_invariant A processed s)
    (hnd : (processed ++ l).Nodup) :
    one_pass_repair_ef1_and_dist_le_invariant A (processed ++ l)
      (List.foldl (one_pass_repair_ef1_and_dist_le_step v) s l) := by
  induction l generalizing processed s with
  | nil =>
    simpa using hinv
  | cons i t ih =>
    have hlist : processed ++ (i :: t) = (processed ++ [i]) ++ t := by simp
    rw [hlist] at hnd
    have hnd_prefix : (processed ++ [i]).Nodup := (List.nodup_append.mp hnd).1
    have hi : i ∉ processed := by
      have hcross := (List.nodup_append.mp hnd_prefix).2.2
      intro himem
      exact hcross i himem i (by simp) rfl
    have hstep := one_pass_repair_ef1_and_dist_le_step_invariant A v processed s i hinv hi
    have hrec := ih (processed ++ [i])
      (one_pass_repair_ef1_and_dist_le_step v s i) hstep hnd
    rw [← hlist] at hrec
    simpa only [List.foldl] using hrec

/-- One-pass repair on lexicographic valuations produces an EF1 allocation at distance at most min(n, m) from the initial allocation. -/
theorem one_pass_repair_ef1_and_dist_le {m n : ℕ}
    (A : Fin m → Fin n) (v : Fin n → Fin m → ℝ)
    (hv : ∀ i, is_lexicographic_valuation (v i))
    (order : List (Fin n)) (hnodup : order.Nodup) (hall : ∀ i, i ∈ order) :
    is_ef1_goods v (one_pass_repair A v order) ∧
      allocation_dist A (one_pass_repair A v order) ≤ min n m := by
  classical
  let step := one_pass_repair_ef1_and_dist_le_step v
  let init : Finset (Fin m) × (Fin m → Fin n) := (Finset.univ, A)
  let sfin := List.foldl step init order
  let B := sfin.2
  have hB : one_pass_repair A v order = B := by
    rw [one_pass_repair_ef1_and_dist_le_eq_foldl]
  have hdist : allocation_dist A (one_pass_repair A v order) ≤ min n m := by
    have h := one_pass_repair_allocation_dist_le A v order hnodup
    have htofin : order.toFinset = Finset.univ := by
      apply Finset.eq_univ_iff_forall.mpr
      intro x
      exact (List.mem_toFinset).mpr (hall x)
    have hlen : order.length = n := by
      have hc := List.toFinset_card_of_nodup hnodup
      rw [htofin, Finset.card_univ, Fintype.card_fin] at hc
      exact hc.symm
    rwa [hlen] at h
  have hinit : one_pass_repair_ef1_and_dist_le_invariant A [] init := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rfl
    · intro x hx
      exfalso
      exact hx (Finset.mem_univ x)
    · intro j
      have hempty :
          Finset.univ.filter (fun x : Fin m => x ∉ init.1 ∧ init.2 x = j) = ∅ := by
        ext x
        dsimp [init]
        simp
      rw [hempty]
      simp
  have hinv_fin : one_pass_repair_ef1_and_dist_le_invariant A order sfin := by
    have h := one_pass_repair_ef1_and_dist_le_fold_invariant A v order [] init hinit
      (by simpa using hnodup)
    simpa [sfin, step, init] using h
  have hretain : ∀ x, x ∈ sfin.1 → B x = A x := by
    simpa [B] using hinv_fin.1
  have hcardsel : ∀ j : Fin n,
      (Finset.univ.filter (fun x : Fin m => x ∉ sfin.1 ∧ B x = j)).card ≤ 1 := by
    simpa [B] using hinv_fin.2.2
  refine ⟨?_, hdist⟩
  intro i j
  obtain ⟨r, hr, hlex⟩ := hv i
  have hpos : ∀ x : Fin m, 0 < v i x := by
    intro x
    have h := lexicographic_valuation_sum_lt (v i) r hr hlex x (∅ : Finset (Fin m))
      (by simp)
    simpa using h
  obtain ⟨pre, post, horder⟩ := List.mem_iff_append.mp (hall i)
  let sbefore := List.foldl step init pre
  let safter := step sbefore i
  have hfin_eq : sfin = List.foldl step safter post := by
    dsimp [sfin, safter, sbefore, init, step]
    rw [show order = pre ++ i :: post from horder]
    rw [List.foldl_append]
    simp only [List.foldl]
  by_cases hbefore : sbefore.1.Nonempty
  · set g := Classical.choose
        (show ∃ g ∈ sbefore.1, ∀ h ∈ sbefore.1, v i h ≤ v i g from
          Finset.exists_max_image sbefore.1 (v i) hbefore) with hgdef
    have hgspec := Classical.choose_spec
      (show ∃ g ∈ sbefore.1, ∀ h ∈ sbefore.1, v i h ≤ v i g from
        Finset.exists_max_image sbefore.1 (v i) hbefore)
    have hgmem : g ∈ sbefore.1 := hgspec.1
    have hgmax : ∀ h ∈ sbefore.1, v i h ≤ v i g := hgspec.2
    have hsafter_rem : safter.1 = sbefore.1.erase g := by
      dsimp [safter, step, one_pass_repair_ef1_and_dist_le_step]
      rw [dif_pos hbefore]
    have hsafter_cur : ∀ x : Fin m,
        safter.2 x = if x = g then i else sbefore.2 x := by
      intro x
      dsimp [safter, step, one_pass_repair_ef1_and_dist_le_step]
      rw [dif_pos hbefore]
    have hg_out_safter : g ∉ safter.1 := by
      rw [hsafter_rem]
      simp
    have hfin_g : sfin.2 g = safter.2 g := by
      rw [hfin_eq]
      exact one_pass_repair_ef1_and_dist_le_fold_cur_of_not_mem v safter post g hg_out_safter
    have hBg : B g = i := by
      dsimp [B]
      rw [hfin_g, hsafter_cur]
      simp
    have hbelow : ∀ x, x ∈ sfin.1 → r x g := by
      intro x hxfin
      have hx_safter : x ∈ safter.1 := by
        have hsub : (List.foldl step safter post).1 ⊆ safter.1 :=
          one_pass_repair_ef1_and_dist_le_fold_rem_subset v safter post
        rw [hfin_eq] at hxfin
        exact hsub hxfin
      have hx_before : x ∈ sbefore.1 :=
        one_pass_repair_ef1_and_dist_le_step_rem_subset v sbefore i hx_safter
      have hxne : x ≠ g := by
        rw [hsafter_rem] at hx_safter
        exact (Finset.mem_erase.mp hx_safter).1
      have hle : v i x ≤ v i g := hgmax x hx_before
      by_contra hrxg
      have hrgx : r g x := by
        by_contra hrgx
        exact hxne (hr.trichotomous x g hrxg hrgx)
      have hlt : v i g < v i x := by
        have h := lexicographic_valuation_sum_lt (v i) r hr hlex x
          ({g} : Finset (Fin m)) (by
            intro y hy
            rw [Finset.mem_singleton] at hy
            exact hy ▸ hrgx)
        simpa using h
      exact (not_lt_of_ge hle) hlt
    have hg_in_Bi : g ∈ bundle_of B i := by
      simp [bundle_of, hBg]
    have hBi_ge_g : v i g ≤ additive_valuation (v i) (bundle_of B i) := by
      have h := Finset.single_le_sum (s := bundle_of B i) (f := v i)
        (fun x _ => le_of_lt (hpos x)) hg_in_Bi
      simpa [additive_valuation] using h
    let S := bundle_of B j
    let T := S.filter (fun x => x ∉ sfin.1)
    have hcardT : T.card ≤ 1 := by
      have hc := hcardsel j
      have heq : T = Finset.univ.filter (fun x : Fin m => x ∉ sfin.1 ∧ B x = j) := by
        ext x
        simp only [T, S, bundle_of, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [heq]
      exact hc
    by_cases hTempty : T = ∅
    · have hSbelow : ∀ x ∈ S, r x g := by
        intro x hxS
        have hxnotT : x ∉ T := by simp [hTempty]
        have hxrem : x ∈ sfin.1 := by
          by_contra hxnot
          exact hxnotT (by simp [T, S, hxS, hxnot])
        exact hbelow x hxrem
      have hsumlt : additive_valuation (v i) S < v i g := by
        dsimp [additive_valuation]
        exact lexicographic_valuation_sum_lt (v i) r hr hlex g S hSbelow
      left
      change additive_valuation (v i) S ≤ additive_valuation (v i) (bundle_of B i)
      exact le_trans (le_of_lt hsumlt) hBi_ge_g
    · have hTnonempty : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTempty
      have hTpos : 0 < T.card := Finset.card_pos.mpr hTnonempty
      have hTone : T.card = 1 := by omega
      obtain ⟨h, hTeq⟩ := Finset.card_eq_one.mp hTone
      have hhT : h ∈ T := by
        rw [hTeq]
        simp
      have hhS : h ∈ S := (Finset.mem_filter.mp hhT).1
      have herase_subset : S.erase h ⊆ sfin.1 := by
        intro x hx
        have hxS : x ∈ S := Finset.mem_of_mem_erase hx
        have hxne : x ≠ h := (Finset.mem_erase.mp hx).1
        by_contra hxnot
        have hxT : x ∈ T := by simp [T, hxS, hxnot]
        have hxh : x = h := by
          rw [hTeq] at hxT
          simpa using hxT
        exact hxne hxh
      have hsumlt : additive_valuation (v i) (S.erase h) < v i g := by
        dsimp [additive_valuation]
        exact lexicographic_valuation_sum_lt (v i) r hr hlex g (S.erase h)
          (fun x hx => hbelow x (herase_subset hx))
      right
      refine ⟨h, hhS, ?_⟩
      change additive_valuation (v i) (S.erase h) ≤ additive_valuation (v i) (bundle_of B i)
      exact le_trans (le_of_lt hsumlt) hBi_ge_g
  · have hbefore_empty : sbefore.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hbefore
    have hsafter_empty : safter.1 = ∅ := by
      dsimp [safter, step, one_pass_repair_ef1_and_dist_le_step]
      simp [hbefore_empty]
    have hfin_empty : sfin.1 = ∅ := by
      have hsub : (List.foldl step safter post).1 ⊆ safter.1 :=
        one_pass_repair_ef1_and_dist_le_fold_rem_subset v safter post
      have hsubfin : sfin.1 ⊆ safter.1 := by
        rw [hfin_eq]
        exact hsub
      rw [hsafter_empty] at hsubfin
      exact (Finset.subset_empty).mp hsubfin
    let S := bundle_of B j
    have hcardS : S.card ≤ 1 := by
      have hc := hcardsel j
      simpa [S, bundle_of, hfin_empty] using hc
    have hBi_nonneg : 0 ≤ additive_valuation (v i) (bundle_of B i) := by
      dsimp [additive_valuation]
      exact Finset.sum_nonneg (fun x _ => le_of_lt (hpos x))
    by_cases hSempty : S = ∅
    · left
      have hzero : additive_valuation (v i) S = 0 := by
        simp [additive_valuation, hSempty]
      change additive_valuation (v i) S ≤ additive_valuation (v i) (bundle_of B i)
      rw [hzero]
      exact hBi_nonneg
    · have hSnonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
      have hSpos : 0 < S.card := Finset.card_pos.mpr hSnonempty
      have hSone : S.card = 1 := by omega
      obtain ⟨h, hSeq⟩ := Finset.card_eq_one.mp hSone
      have hhS : h ∈ S := by
        rw [hSeq]
        simp
      right
      refine ⟨h, hhS, ?_⟩
      have herase_empty : S.erase h = ∅ := by
        rw [hSeq]
        simp
      have hzero : additive_valuation (v i) (S.erase h) = 0 := by
        simp [additive_valuation, herase_empty]
      change additive_valuation (v i) (S.erase h) ≤ additive_valuation (v i) (bundle_of B i)
      rw [hzero]
      exact hBi_nonneg
