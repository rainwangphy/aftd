import AFTD.Prelude
import AFTD.Kb.Tcs.PhiFamily
import AFTD.Kb.Tcs.IsMinimalPiCover
import AFTD.Kb.Tcs.PhiMax

/-!
# op_4069_upper_bound_proposition_one_one

Topic: combinatorics   Node: 9b14b9f1363c

Provenance: formalization of a published result. Source: scout/2612-27071-maximum-number-of-minimal-covers-of-a-family.md:121

For all natural numbers k and p with 3 ≤ p ≤ k, the supremum phi_max k p p of minimal (p, p)-covers of k-uniform hypergraphs is at most (Nat.choose k p) * k^p.
-/

open scoped Classical
open Finset

def op_4069_upper_bound_proposition_one_one_list_extensions (G : Finset ℕ → Finset ℕ) (A : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m + 1 => (op_4069_upper_bound_proposition_one_one_list_extensions G A m).biUnion fun l =>
      (G (A ∪ l.toFinset)).image fun y => l ++ [y]

theorem op_4069_upper_bound_proposition_one_one_card_list_extensions_le (G : Finset ℕ → Finset ℕ) (A : Finset ℕ) (k : ℕ)
    (hG : ∀ S, (G S).card ≤ k) (m : ℕ) :
    (op_4069_upper_bound_proposition_one_one_list_extensions G A m).card ≤ k ^ m := by
  induction m with
  | zero => simp [op_4069_upper_bound_proposition_one_one_list_extensions]
  | succ m ih =>
    rw [op_4069_upper_bound_proposition_one_one_list_extensions, pow_succ]
    have hle := card_biUnion_le
      (s := op_4069_upper_bound_proposition_one_one_list_extensions G A m)
      (t := fun l => (G (A ∪ l.toFinset)).image fun y => l ++ [y])
    refine hle.trans ?_
    have hterm : ∀ l ∈ op_4069_upper_bound_proposition_one_one_list_extensions G A m,
        ((G (A ∪ l.toFinset)).image fun y => l ++ [y]).card ≤ k := by
      intro l _
      refine card_image_le.trans (hG _)
    have hsum : ∑ x ∈ op_4069_upper_bound_proposition_one_one_list_extensions G A m,
        ((G (A ∪ x.toFinset)).image fun y => x ++ [y]).card ≤
        ∑ x ∈ op_4069_upper_bound_proposition_one_one_list_extensions G A m, k := sum_le_sum hterm
    refine hsum.trans ?_
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right k ih

lemma op_4069_upper_bound_proposition_one_one_toFinset_append_singleton (l : List ℕ) (y : ℕ) :
    (l ++ [y]).toFinset = insert y l.toFinset := by
  ext x
  simp

lemma op_4069_upper_bound_proposition_one_one_list_extensions_step_mem (G : Finset ℕ → Finset ℕ) (A : Finset ℕ) (m : ℕ)
    (l : List ℕ) (hl : l ∈ op_4069_upper_bound_proposition_one_one_list_extensions G A m) (y : ℕ)
    (hy : y ∈ G (A ∪ l.toFinset)) :
    l ++ [y] ∈ op_4069_upper_bound_proposition_one_one_list_extensions G A (m + 1) := by
  rw [op_4069_upper_bound_proposition_one_one_list_extensions, mem_biUnion]
  exact ⟨l, hl, mem_image.mpr ⟨y, hy, rfl⟩⟩

lemma op_4069_upper_bound_proposition_one_one_card_union_of_subset_sdiff (A C : Finset ℕ) (B : Finset ℕ) (hB : B ⊆ C \ A) :
    (A ∪ B).card = A.card + B.card := by
  have hd : Disjoint A B := by
    rw [disjoint_iff_ne]
    intro x hxA y hyB
    have : y ∉ A := (mem_sdiff.mp (hB hyB)).2
    rintro rfl
    exact this hxA
  exact card_union_of_disjoint hd

noncomputable def op_4069_upper_bound_proposition_one_one_witness_edge
    (F : Finset (Finset ℕ)) (e0 : Finset ℕ) (p : ℕ) (S : Finset ℕ) : Finset ℕ :=
  if h : ∃ e ∈ F, (S ∩ e).card < p then Classical.choose h else e0

lemma op_4069_upper_bound_proposition_one_one_witness_edge_card_le
    (F : Finset (Finset ℕ)) (e0 : Finset ℕ) (he0 : e0 ∈ F) (k p : ℕ)
    (hF : ∀ e ∈ F, e.card = k) (S : Finset ℕ) :
    (op_4069_upper_bound_proposition_one_one_witness_edge F e0 p S).card ≤ k := by
  unfold op_4069_upper_bound_proposition_one_one_witness_edge
  split_ifs with h
  · have := (Classical.choose_spec h).1
    rw [hF _ this]
  · rw [hF _ he0]

lemma op_4069_upper_bound_proposition_one_one_exists_witness_elem
    (F : Finset (Finset ℕ)) (e0 : Finset ℕ) (p : ℕ)
    (C S : Finset ℕ) (hC : is_minimal_pi_cover F p p C) (hSC : S ⊂ C) :
    ∃ y ∈ op_4069_upper_bound_proposition_one_one_witness_edge F e0 p S, y ∈ C \ S := by
  have hcov : ∀ e ∈ F, p ≤ (C ∩ e).card := hC.2.1
  have hmin : ∀ C' ⊂ C, ∃ e ∈ F, (C' ∩ e).card < p := hC.2.2
  obtain ⟨e', he'F, he'lt⟩ := hmin S hSC
  have hex : ∃ e ∈ F, (S ∩ e).card < p := ⟨e', he'F, he'lt⟩
  have heF : op_4069_upper_bound_proposition_one_one_witness_edge F e0 p S ∈ F := by
    unfold op_4069_upper_bound_proposition_one_one_witness_edge
    rw [dif_pos hex]
    exact (Classical.choose_spec hex).1
  have hlt : (S ∩ op_4069_upper_bound_proposition_one_one_witness_edge F e0 p S).card < p := by
    unfold op_4069_upper_bound_proposition_one_one_witness_edge
    rw [dif_pos hex]
    exact (Classical.choose_spec hex).2
  have hge : p ≤ (C ∩ op_4069_upper_bound_proposition_one_one_witness_edge F e0 p S).card := hcov _ heF
  have hsub : S ∩ op_4069_upper_bound_proposition_one_one_witness_edge F e0 p S ⊆
      C ∩ op_4069_upper_bound_proposition_one_one_witness_edge F e0 p S := by
    intro x hx
    rw [mem_inter] at hx ⊢
    exact ⟨hSC.1 hx.1, hx.2⟩
  have hne : S ∩ op_4069_upper_bound_proposition_one_one_witness_edge F e0 p S ≠
      C ∩ op_4069_upper_bound_proposition_one_one_witness_edge F e0 p S := by
    intro heq
    rw [heq] at hlt
    omega
  have hss : S ∩ op_4069_upper_bound_proposition_one_one_witness_edge F e0 p S ⊂
      C ∩ op_4069_upper_bound_proposition_one_one_witness_edge F e0 p S :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  obtain ⟨y, hyCe, hynot⟩ := exists_of_ssubset hss
  rw [mem_inter] at hyCe
  refine ⟨y, hyCe.2, ?_⟩
  rw [mem_sdiff]
  refine ⟨hyCe.1, ?_⟩
  intro hyS
  exact hynot (mem_inter.mpr ⟨hyS, hyCe.2⟩)

lemma op_4069_upper_bound_proposition_one_one_exists_extension
    (F : Finset (Finset ℕ)) (e0 : Finset ℕ) (p : ℕ)
    (C : Finset ℕ) (hC : is_minimal_pi_cover F p p C)
    (A : Finset ℕ) (hAC : A ⊆ C) (hA : A.card = p) :
    ∃ l ∈ op_4069_upper_bound_proposition_one_one_list_extensions
        (op_4069_upper_bound_proposition_one_one_witness_edge F e0 p) A p,
      C = A ∪ l.toFinset := by
  have h_ind : ∀ m ≤ p, ∃ l ∈ op_4069_upper_bound_proposition_one_one_list_extensions
        (op_4069_upper_bound_proposition_one_one_witness_edge F e0 p) A m,
      l.toFinset ⊆ C \ A ∧ l.toFinset.card = m := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨[], by simp [op_4069_upper_bound_proposition_one_one_list_extensions], by simp⟩
    | succ m ih =>
      intro hmp
      have hmlt : m < p := by omega
      obtain ⟨l, hl_ext, hl_sub, hl_card⟩ := ih (by omega)
      set S := A ∪ l.toFinset
      have hSC_sub : S ⊆ C := by
        intro x hx
        rw [mem_union] at hx
        rcases hx with hxA | hxl
        · exact hAC hxA
        · exact (mem_sdiff.mp (hl_sub hxl)).1
      have hScard : S.card = p + m := by
        have := op_4069_upper_bound_proposition_one_one_card_union_of_subset_sdiff A C l.toFinset hl_sub
        rw [hA, hl_card] at this
        exact this
      have hSC_lt : S.card < C.card := by
        rw [hC.1, hScard]
        omega
      have hSC : S ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hSC_sub, by
        rintro rfl
        omega⟩
      obtain ⟨y, hy_ext, hy_diff⟩ := op_4069_upper_bound_proposition_one_one_exists_witness_elem F e0 p C S hC hSC
      rw [mem_sdiff] at hy_diff
      have hyC := hy_diff.1
      have hynotS := hy_diff.2
      rw [mem_union, not_or] at hynotS
      have hyA : y ∉ A := hynotS.1
      have hyl : y ∉ l.toFinset := hynotS.2
      have hy_sub : insert y l.toFinset ⊆ C \ A := by
        intro x hx
        rw [mem_insert] at hx
        rcases hx with rfl | hx
        · rw [mem_sdiff]; exact ⟨hyC, hyA⟩
        · exact hl_sub hx
      have hy_card : (insert y l.toFinset).card = m + 1 := by
        rw [Finset.card_insert_of_notMem hyl, hl_card]
      have hl_succ : l ++ [y] ∈ op_4069_upper_bound_proposition_one_one_list_extensions
          (op_4069_upper_bound_proposition_one_one_witness_edge F e0 p) A (m + 1) :=
        op_4069_upper_bound_proposition_one_one_list_extensions_step_mem
          (op_4069_upper_bound_proposition_one_one_witness_edge F e0 p) A m l hl_ext y hy_ext
      refine ⟨l ++ [y], hl_succ, ?_, ?_⟩
      · rw [op_4069_upper_bound_proposition_one_one_toFinset_append_singleton]; exact hy_sub
      · rw [op_4069_upper_bound_proposition_one_one_toFinset_append_singleton]; exact hy_card
  obtain ⟨l, hl_ext, hl_sub, hl_card⟩ := h_ind p le_rfl
  refine ⟨l, hl_ext, ?_⟩
  have hsub : A ∪ l.toFinset ⊆ C := by
    intro x hx
    rw [mem_union] at hx
    rcases hx with hxA | hxl
    · exact hAC hxA
    · exact (mem_sdiff.mp (hl_sub hxl)).1
  have hcard : (A ∪ l.toFinset).card = C.card := by
    have := op_4069_upper_bound_proposition_one_one_card_union_of_subset_sdiff A C l.toFinset hl_sub
    rw [hA, hl_card] at this
    rw [this, hC.1]
  exact (eq_of_subset_of_card_le hsub (ge_of_eq hcard)).symm

lemma op_4069_upper_bound_proposition_one_one_phi_family_empty (p : ℕ) (hp : 1 ≤ p) :
    phi_family (∅ : Finset (Finset ℕ)) p p = 0 := by
  unfold phi_family
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro C _ hC2
  obtain ⟨hcard, _, hmin⟩ := hC2
  have hne : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp only [Finset.card_empty] at hcard
    omega
  obtain ⟨x, hx⟩ := hne
  have hss : C.erase x ⊂ C := Finset.erase_ssubset hx
  obtain ⟨e, he, _⟩ := hmin (C.erase x) hss
  simp at he

theorem op_4069_upper_bound_proposition_one_one_phi_family_le
    (k p : ℕ) (hp : 1 ≤ p) (F : Finset (Finset ℕ)) (hF : ∀ e ∈ F, e.card = k) :
    phi_family F p p ≤ Nat.choose k p * k ^ p := by
  by_cases hFe : F = ∅
  · rw [hFe, op_4069_upper_bound_proposition_one_one_phi_family_empty p hp]
    exact Nat.zero_le _
  have hF_nonempty : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFe
  obtain ⟨e0, he0⟩ := hF_nonempty
  have he0_card : e0.card = k := hF e0 he0
  set G := op_4069_upper_bound_proposition_one_one_witness_edge F e0 p
  have hG_card : ∀ S, (G S).card ≤ k := fun S =>
    op_4069_upper_bound_proposition_one_one_witness_edge_card_le F e0 he0 k p hF S
  set U := (e0.powersetCard p).biUnion fun A =>
    (op_4069_upper_bound_proposition_one_one_list_extensions G A p).image fun l => A ∪ l.toFinset
  have hsub : {C ∈ (F.biUnion id).powerset | is_minimal_pi_cover F p p C} ⊆ U := by
    intro C hC
    rw [mem_filter] at hC
    have hC_cov : is_minimal_pi_cover F p p C := hC.2
    have hcov_e0 : p ≤ (C ∩ e0).card := hC_cov.2.1 e0 he0
    obtain ⟨A, hA_sub, hA_card⟩ := le_card_iff_exists_subset_card.mp hcov_e0
    have hAe0 : A ⊆ e0 := fun x hx => (mem_inter.mp (hA_sub hx)).2
    have hAC : A ⊆ C := fun x hx => (mem_inter.mp (hA_sub hx)).1
    have hA_mem : A ∈ e0.powersetCard p := mem_powersetCard.mpr ⟨hAe0, hA_card⟩
    obtain ⟨l, hl_ext, rfl⟩ := op_4069_upper_bound_proposition_one_one_exists_extension F e0 p C hC_cov A hAC hA_card
    rw [mem_biUnion]
    refine ⟨A, hA_mem, ?_⟩
    rw [mem_image]
    exact ⟨l, hl_ext, rfl⟩
  have hcard_le : {C ∈ (F.biUnion id).powerset | is_minimal_pi_cover F p p C}.card ≤ U.card :=
    card_le_card hsub
  unfold phi_family
  refine hcard_le.trans ?_
  have hU_le : U.card ≤ ∑ A ∈ e0.powersetCard p,
      ((op_4069_upper_bound_proposition_one_one_list_extensions G A p).image fun l => A ∪ l.toFinset).card :=
    card_biUnion_le
  refine hU_le.trans ?_
  have hterm : ∀ A ∈ e0.powersetCard p,
      ((op_4069_upper_bound_proposition_one_one_list_extensions G A p).image fun l => A ∪ l.toFinset).card ≤ k ^ p := by
    intro A _
    refine card_image_le.trans ?_
    exact op_4069_upper_bound_proposition_one_one_card_list_extensions_le G A k hG_card p
  have hsum_le : ∑ A ∈ e0.powersetCard p,
      ((op_4069_upper_bound_proposition_one_one_list_extensions G A p).image fun l => A ∪ l.toFinset).card ≤
      ∑ A ∈ e0.powersetCard p, k ^ p := sum_le_sum hterm
  refine hsum_le.trans ?_
  rw [sum_const, smul_eq_mul, card_powersetCard, he0_card]

/-- Upper bound from Proposition 1.1 on phi_max k p p. -/
theorem op_4069_upper_bound_proposition_one_one : ∀ (k p : ℕ) (hp : 3 ≤ p) (hk : p ≤ k), phi_max k p p ≤ Nat.choose k p * k ^ p := by
  intro k p hp _hk
  have hp1 : 1 ≤ p := by omega
  unfold phi_max
  have hne : {n : ℕ | ∃ F : Finset (Finset ℕ), (∀ e ∈ F, e.card = k) ∧ phi_family F p p = n}.Nonempty := by
    use 0
    refine ⟨∅, by simp, op_4069_upper_bound_proposition_one_one_phi_family_empty p hp1⟩
  apply csSup_le hne
  rintro n ⟨F, hF, rfl⟩
  exact op_4069_upper_bound_proposition_one_one_phi_family_le k p hp1 F hF
