import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileTraceCount
import AFTD.Kb.Tcs.IsSunflower

/-!
# op_4154_length_one

Topic: information   Node: f97e6535efd7

Provenance: original. Related work: arXiv:2612.27023

For integers t, c ≥ 2, at block length n = 1, every family F of t distinct c-element subsets covering Fin q satisfies coloring_profile_trace_count F 1 ≤ S_max, where S_max is the supremum over a < c of the sum over j from 0 to 1 of a^j * (c - a)^(1 - j) * Nat.choose (t * (j + 1) - j) (1 - j), with equality if and only if F is a sunflower with kernel C achieving this maximum.
-/

private lemma op_4154_length_one_trace_count_one {q : ℕ} (F : Finset (Finset (Fin q)))
    (hcov : F.biUnion id = Finset.univ) :
    coloring_profile_trace_count F 1 = q := by
  unfold coloring_profile_trace_count
  let g : (Fin 1 → Fin q) → ({I // I ∈ F} → List (Fin q)) :=
    fun w I => List.filter (fun x => decide (x ∈ (I : Finset (Fin q)))) (List.ofFn w)
  change (Finset.image g (Finset.univ : Finset (Fin 1 → Fin q))).card = q
  have hof : ∀ w : Fin 1 → Fin q, List.ofFn w = [w 0] := by
    intro w
    rw [List.ofFn_succ]
    simp
  have hinj : Function.Injective g := by
    intro w1 w2 h
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    rw [hi]
    by_contra hne
    have hxmem : w1 0 ∈ F.biUnion id := by rw [hcov]; simp
    rw [Finset.mem_biUnion] at hxmem
    obtain ⟨I, hIF, hxI⟩ := hxmem
    have hxI' : w1 0 ∈ I := by simpa using hxI
    have hI := congrFun h ⟨I, hIF⟩
    simp only [g] at hI
    rw [hof w1, hof w2] at hI
    have hleft : List.filter (fun x => decide (x ∈ I)) [w1 0] = [w1 0] := by
      simp [hxI']
    have hright : List.filter (fun x => decide (x ∈ I)) [w2 0] = [] ∨
        List.filter (fun x => decide (x ∈ I)) [w2 0] = [w2 0] := by
      by_cases hy : w2 0 ∈ I
      · right; simp [hy]
      · left; simp [hy]
    rw [hleft] at hI
    rcases hright with hr | hr
    · rw [hr] at hI; simp at hI
    · rw [hr] at hI
      have : w1 0 = w2 0 := by simpa using hI
      exact hne this
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  simp

private lemma op_4154_length_one_S_eval (t c a : ℕ) :
    (∑ j ∈ Finset.range 2, a ^ j * (c - a) ^ (1 - j) *
      Nat.choose (t * (j + 1) + 1 - j - 1) (1 - j)) = t * (c - a) + a := by
  simp [Finset.sum_range_succ, Nat.choose_one_right, Nat.choose_zero_right]
  ring

private lemma op_4154_length_one_pairwiseDisjoint_of_card_biUnion_eq_sum
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {f : α → Finset β}
    (h : (s.biUnion f).card = ∑ a ∈ s, (f a).card) :
    (s : Set α).PairwiseDisjoint f := by
  classical
  revert h
  refine Finset.induction_on s ?base ?step
  · intro h a ha
    simp at ha
  · intro a s ha ih h
    rw [Finset.biUnion_insert, Finset.sum_insert ha] at h
    have hUle : (s.biUnion f).card ≤ ∑ x ∈ s, (f x).card := Finset.card_biUnion_le
    have hule : (f a ∪ s.biUnion f).card ≤ (f a).card + (s.biUnion f).card :=
      Finset.card_union_le _ _
    have hUeq : (s.biUnion f).card = ∑ x ∈ s, (f x).card := by omega
    have hUneck : (f a ∪ s.biUnion f).card = (f a).card + (s.biUnion f).card := by omega
    have hInter0 : (f a ∩ s.biUnion f).card = 0 := by
      have hcu := Finset.card_union_add_card_inter (f a) (s.biUnion f)
      omega
    have hInter : f a ∩ s.biUnion f = ∅ := (Finset.card_eq_zero.mp hInter0)
    have hs : (s : Set α).PairwiseDisjoint f := ih hUeq
    intro x hx y hy hxy
    rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hxs
    · rcases hy with rfl | hys
      · exact (hxy rfl).elim
      · have hsub : f x ∩ f y ⊆ f x ∩ s.biUnion f :=
          Finset.inter_subset_inter (Finset.Subset.refl _) (Finset.subset_biUnion_of_mem f hys)
        have hempty : f x ∩ f y = ∅ := by
          apply Finset.subset_empty.mp
          simpa [hInter] using hsub
        exact Finset.disjoint_iff_inter_eq_empty.mpr hempty
    · rcases hy with rfl | hys
      · have hsub : f x ∩ f y ⊆ s.biUnion f ∩ f y :=
          Finset.inter_subset_inter (Finset.subset_biUnion_of_mem f hxs) (Finset.Subset.refl _)
        have hempty : f x ∩ f y = ∅ := by
          apply Finset.subset_empty.mp
          rw [Finset.inter_comm (s.biUnion f) (f y)] at hsub
          simpa [hInter] using hsub
        exact Finset.disjoint_iff_inter_eq_empty.mpr hempty
      · exact hs hxs hys hxy

private lemma op_4154_length_one_S_eq_Smax_iff (t c a : ℕ) (ht : 2 ≤ t)
    (ha : a < c) :
    (t * (c - a) + a = t * c) ↔ a = 0 := by
  constructor
  · intro h
    by_contra hne
    have hapos : 0 < a := Nat.pos_of_ne_zero hne
    have hcaseq : c = (c - a) + a := (Nat.sub_add_cancel (le_of_lt ha)).symm
    have htc : t * c = t * (c - a) + t * a := by
      conv_lhs => rw [hcaseq]
      rw [Nat.mul_add]
    rw [htc] at h
    have haeq : a = t * a := by omega
    have ht1 : 1 < t := by omega
    have hlt : a < t * a := by
      have := Nat.mul_lt_mul_of_pos_left ht1 hapos
      simpa [Nat.mul_comm] using this
    rw [← haeq] at hlt
    exact lt_irrefl a hlt
  · intro h
    subst h
    simp

private lemma op_4154_length_one_kernel_card_lt
    {q t c : ℕ} (F : Finset (Finset (Fin q))) (C : Finset (Fin q))
    (hFcard : F.card = t) (ht : 2 ≤ t)
    (hIcard : ∀ I ∈ F, I.card = c)
    (hsun : IsSunflower F C) : C.card < c := by
  obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  have hCsubA : C ⊆ A := hsun.1 A hA
  have hle : C.card ≤ c := by
    rw [← hIcard A hA]
    exact Finset.card_le_card hCsubA
  refine lt_of_le_of_ne hle ?_
  intro hceq
  have hmem : ∀ I ∈ F, I = C := by
    intro I hI
    have hCI : C ⊆ I := hsun.1 I hI
    have hcards : I.card ≤ C.card := by rw [hceq, hIcard I hI]
    exact (Finset.eq_of_subset_of_card_le hCI hcards).symm
  have hFsub : F ⊆ {C} := by
    intro I hI
    simp [hmem I hI]
  have hle1 : F.card ≤ ({C} : Finset (Finset (Fin q))).card := Finset.card_le_card hFsub
  simp at hle1
  omega

private lemma op_4154_length_one_sum_card_eq
    {q : ℕ} (F : Finset (Finset (Fin q))) (t c : ℕ)
    (hFcard : F.card = t) (hIcard : ∀ I ∈ F, I.card = c) :
    ∑ I ∈ F, (id I : Finset (Fin q)).card = t * c := by
  have h1 : ∑ I ∈ F, (id I : Finset (Fin q)).card = ∑ I ∈ F, c := by
    refine Finset.sum_congr rfl ?_
    intro I hI
    simp [hIcard I hI]
  have h2 : ∑ I ∈ F, c = F.card * c := by simp
  rw [h1, h2, hFcard]

private lemma op_4154_length_one_eq_imp_sunflower
    {t c q : ℕ} (F : Finset (Finset (Fin q)))
    (hFcard : F.card = t) (hIcard : ∀ I ∈ F, I.card = c)
    (hcov : F.biUnion id = Finset.univ)
    (hqtc : q = t * c) :
    IsSunflower F ∅ := by
  have hsum : ∑ I ∈ F, (id I : Finset (Fin q)).card = t * c :=
    op_4154_length_one_sum_card_eq F t c hFcard hIcard
  have hcard_union : (F.biUnion id).card = ∑ I ∈ F, (id I : Finset (Fin q)).card := by
    calc
      (F.biUnion id).card = (Finset.univ : Finset (Fin q)).card := by rw [hcov]
      _ = q := by simp
      _ = t * c := hqtc
      _ = ∑ I ∈ F, (id I : Finset (Fin q)).card := hsum.symm
  have hpw : (F : Set (Finset (Fin q))).PairwiseDisjoint id := by
    exact op_4154_length_one_pairwiseDisjoint_of_card_biUnion_eq_sum hcard_union
  refine ⟨?_, ?_⟩
  · intro A hA
    exact Finset.empty_subset A
  · intro A hA B hB hne
    have hdisj : Disjoint (id A) (id B) := hpw hA hB hne
    exact Finset.disjoint_iff_inter_eq_empty.mp hdisj

/-- At block length n = 1, the sunflower envelope inequality holds with equality if and only if the profile is a sunflower achieving the maximum. -/
theorem op_4154_length_one
    (t c : ℕ) (ht : 2 ≤ t) (hc : 2 ≤ c) :
    ∀ (q : ℕ) (F : Finset (Finset (Fin q))),
      F.card = t → (∀ I ∈ F, I.card = c) → F.biUnion id = Finset.univ →
      let S : ℕ → ℕ := fun a => ∑ j ∈ Finset.range 2, a ^ j * (c - a) ^ (1 - j) * Nat.choose (t * (j + 1) + 1 - j - 1) (1 - j)
      let S_max : ℕ := (Finset.range c).sup S
      coloring_profile_trace_count F 1 ≤ S_max ∧
      (coloring_profile_trace_count F 1 = S_max ↔
        ∃ C : Finset (Fin q), IsSunflower F C ∧ S C.card = S_max) := by
  intro q F hFcard hIcard hcov
  dsimp only
  set S : ℕ → ℕ := fun a => ∑ j ∈ Finset.range 2, a ^ j * (c - a) ^ (1 - j) * Nat.choose (t * (j + 1) + 1 - j - 1) (1 - j) with hS
  set S_max : ℕ := (Finset.range c).sup S with hSmaxdef
  have htrace : coloring_profile_trace_count F 1 = q :=
    op_4154_length_one_trace_count_one F hcov
  have hS_eval : ∀ a, S a = t * (c - a) + a := by
    intro a
    rw [hS]
    exact op_4154_length_one_S_eval t c a
  have hSmax : S_max = t * c := by
    rw [hSmaxdef]
    apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro a ha
      rw [hS_eval]
      have hale : a ≤ c := le_of_lt (Finset.mem_range.mp ha)
      calc
        t * (c - a) + a ≤ t * (c - a) + t * a := by
          gcongr
          exact Nat.le_mul_of_pos_left a (by omega : 0 < t)
        _ = t * ((c - a) + a) := by rw [Nat.mul_add]
        _ = t * c := by rw [Nat.sub_add_cancel hale]
    · have h0mem : 0 ∈ Finset.range c := Finset.mem_range.mpr (by omega)
      have hle := Finset.le_sup (s := Finset.range c) (f := S) h0mem
      rw [hS_eval] at hle
      simpa using hle
  have hsum : ∑ I ∈ F, (id I : Finset (Fin q)).card = t * c :=
    op_4154_length_one_sum_card_eq F t c hFcard hIcard
  have hunion_le : q ≤ t * c := by
    calc
      q = (Finset.univ : Finset (Fin q)).card := by simp
      _ = (F.biUnion id).card := by rw [hcov]
      _ ≤ ∑ I ∈ F, (id I : Finset (Fin q)).card := Finset.card_biUnion_le
      _ = t * c := hsum
  refine ⟨?_, ?_⟩
  · calc
      coloring_profile_trace_count F 1 = q := htrace
      _ ≤ t * c := hunion_le
      _ = S_max := hSmax.symm
  · rw [htrace, hSmax]
    constructor
    · intro hq
      refine ⟨∅, ?_, ?_⟩
      · exact op_4154_length_one_eq_imp_sunflower F hFcard hIcard hcov hq
      · change (∑ j ∈ Finset.range 2, (0 : ℕ) ^ j * (c - 0) ^ (1 - j) *
            Nat.choose (t * (j + 1) + 1 - j - 1) (1 - j)) = t * c
        rw [op_4154_length_one_S_eval t c 0]
        simp
    · rintro ⟨C, hsun, hSeq⟩
      have hcardlt : C.card < c :=
        op_4154_length_one_kernel_card_lt F C hFcard ht hIcard hsun
      have hc0 : C.card = 0 := by
        have hEq : t * (c - C.card) + C.card = t * c := by
          rw [← hS_eval C.card]
          exact hSeq
        exact (op_4154_length_one_S_eq_Smax_iff t c C.card ht hcardlt).mp hEq
      have hCempty : C = ∅ := Finset.card_eq_zero.mp hc0
      subst C
      have hpw : (F : Set (Finset (Fin q))).PairwiseDisjoint id := by
        intro A hA B hB hne
        exact Finset.disjoint_iff_inter_eq_empty.mpr (hsun.2 A hA B hB hne)
      have hcardbi : (F.biUnion id).card = ∑ A ∈ F, (id A : Finset (Fin q)).card :=
        Finset.card_biUnion hpw
      calc
        q = (Finset.univ : Finset (Fin q)).card := by simp
        _ = (F.biUnion id).card := by rw [hcov]
        _ = ∑ A ∈ F, (id A : Finset (Fin q)).card := hcardbi
        _ = t * c := hsum
