import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseSubsetTelescope

/-!
# prefix_two_sparse_subset_rank

Topic: combinatorics   Node: 55dfbc32cb1c

Provenance: helper lemma. OP-4561, IN-3025, Section 6 of https://hexagonmath.org/pdf/2612.08645v1. Restriction on the centered inequalities underlying prefix_two_sparse_star_neighbor_cuts. The positive spanning size bound is standard, see https://publications.lib.chalmers.se/records/fulltext/93561/93561.pdf#page=114. The use for time-varying subset bounds is specific to this campaign.

Let F_0 through F_d be real functions on subsets of d labels, with F_d=F_0. Suppose C is nonnegative, F_0 of the empty set is nonnegative, and F_0 on the complement of R is at most C times (1+|R|) for every R. At step i, F cannot decrease on sets avoiding i. For disjoint S,T avoiding i, the next values on S with i and T with i must sum to at least two plus the old values on S and T. Then d ≤ C+2(C+1)r where r is the dimension of the real linear span of the d differences F_(i+1) minus F_i.
-/

open Finset

private theorem bfRankSparse {ι X : Type} [Fintype ι] (g : ι → X → ℝ) (s : Finset ι) :
    ∃ t : Finset ι, LinearIndepOn ℝ g (t : Set ι) ∧
      ∃ w : ι → ℝ, (∀ i ∈ t, 0 ≤ w i) ∧ (∑ i ∈ t, w i • g i) = ∑ i ∈ s, g i := by
  classical
  let good := fun t : Finset ι => ∃ w : ι → ℝ, (∀ i ∈ t, 0 ≤ w i) ∧
    (∑ i ∈ t, w i • g i) = ∑ i ∈ s, g i
  have start : good s := ⟨fun _ => 1, fun _ _ => zero_le_one, by simp⟩
  obtain ⟨t, ht, hmin⟩ := (Finset.univ.filter good).exists_min_image Finset.card
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, start⟩⟩
  refine ⟨t, ?_, (Finset.mem_filter.mp ht).2⟩
  obtain ⟨w, hw, hsum⟩ := (Finset.mem_filter.mp ht).2
  by_contra dep
  obtain ⟨f, hf, i, hi, hne⟩ := not_linearIndepOn_finset_iff.mp dep
  have rel : ∃ b : ι → ℝ, (∑ j ∈ t, b j • g j) = 0 ∧ ∃ j ∈ t, 0 < b j := by
    rcases lt_or_gt_of_ne hne with hn | hp
    · exact ⟨fun j => -f j, by simp only [neg_smul, Finset.sum_neg_distrib, hf, neg_zero],
        i, hi, neg_pos.mpr hn⟩
    · exact ⟨f, hf, i, hi, hp⟩
  obtain ⟨b, hb, k, hk, hp⟩ := rel
  obtain ⟨a, ha, best⟩ := (t.filter (fun j => 0 < b j)).exists_min_image
    (fun j => w j / b j) ⟨k, Finset.mem_filter.mpr ⟨hk, hp⟩⟩
  obtain ⟨hat, hba⟩ := Finset.mem_filter.mp ha
  let z := fun j => w j - (w a / b a) * b j
  have za : z a = 0 := by simp only [z, div_mul_cancel₀ _ hba.ne', sub_self]
  apply (Finset.card_erase_lt_of_mem hat).not_ge
  apply hmin
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, ?_, ?_⟩
  · intro j hj
    have hjt := (Finset.mem_erase.mp hj).2
    apply sub_nonneg.mpr
    by_cases pos : 0 < b j
    · exact (le_div_iff₀ pos).mp (best j (Finset.mem_filter.mpr ⟨hjt, pos⟩))
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hw a hat) hba.le)
        (le_of_not_gt pos)) (hw j hjt)
  · calc
      ∑ j ∈ t.erase a, z j • g j = ∑ j ∈ t, z j • g j :=
        Finset.sum_erase _ (by rw [za, zero_smul])
      _ = ∑ i ∈ s, g i := by
        simp only [z, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
          hb, smul_zero, sub_zero, hsum]

private theorem bfRankCore {ι X : Type} [Fintype ι] [Fintype X]
    (g : ι → X → ℝ) (hz : ∑ i, g i = 0) :
    ∃ R : Finset ι, R.card ≤ 2 * Module.finrank ℝ (Submodule.span ℝ (Set.range g)) ∧
      ∀ x : X, (∀ i ∈ R, 0 ≤ g i x) → ∀ i, g i x = 0 := by
  classical
  have bound (s : Finset ι) (hs : LinearIndepOn ℝ g (s : Set ι)) :
      s.card ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range g)) := by
    have sub : Set.range (fun i : (s : Set ι) => g i) ⊆ Set.range g :=
      fun _ ⟨i, hi⟩ => ⟨i.val, hi⟩
    have le := Submodule.finrank_mono (Submodule.span_mono (R := ℝ) sub)
    rw [finrank_span_eq_card hs] at le
    simpa using le
  obtain ⟨b, _, _, hspan, hind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℝ g) (Set.empty_subset (Set.univ : Set ι))
  let B := b.toFinset
  have hB : LinearIndepOn ℝ g (B : Set ι) := by simpa [B] using hind
  obtain ⟨t, ht, w, hw, he⟩ := bfRankSparse g Bᶜ
  refine ⟨B ∪ t, ?_, ?_⟩
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (bound B hB) (bound t ht))
  intro x hx i
  have nonneg (j) (hj : j ∈ B) : 0 ≤ g j x := hx j (Finset.mem_union_left _ hj)
  have extra : 0 ≤ ∑ j ∈ t, w j * g j x :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (hx j (Finset.mem_union_right _ hj))
  have both : (∑ j ∈ B, g j) + (∑ j ∈ t, w j • g j) = 0 := by
    rw [he, Finset.sum_add_sum_compl, hz]
  have h := congrFun both x
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  have z : (∑ j ∈ B, g j x) = 0 :=
    le_antisymm (by linarith only [h, extra]) (Finset.sum_nonneg nonneg)
  have each := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp z
  have sp : g i ∈ Submodule.span ℝ (g '' b) :=
    hspan (Set.mem_image_of_mem g (Set.mem_univ i))
  have van (u : X → ℝ) (hu : u ∈ Submodule.span ℝ (g '' b)) : u x = 0 := by
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      exact each j (by simpa [B] using hj)
    | zero => rfl
    | add y z _ _ hy hz => simp [hy, hz]
    | smul a y _ hy => simp [hy]
  exact van (g i) sp

theorem prefix_two_sparse_subset_rank (d : ℕ)
    (F : ℕ → Finset (Fin d) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hloop : F d = F 0) (h0 : 0 ≤ F 0 ∅)
    (hcap : ∀ R, F 0 (univ \ R) ≤ C * ((R.card : ℝ) + 1))
    (hmono : ∀ i : Fin d, ∀ S, i ∉ S → F i.val S ≤ F (i.val+1) S)
    (hpair : ∀ i : Fin d, ∀ S T, Disjoint S T → i ∉ S → i ∉ T →
      2 ≤ F (i.val+1) (insert i S) + F (i.val+1) (insert i T) - F i.val S - F i.val T) :
    (d : ℝ) ≤ C + 2 * (C + 1) *
      (Module.finrank ℝ (Submodule.span ℝ
        (Set.range (fun i : Fin d => F (i.val+1) - F i.val))) : ℝ) := by
  let g := fun i : Fin d => F (i.val+1) - F i.val
  have hsum : ∑ i, g i = 0 := by
    unfold g
    rw [Fin.sum_univ_eq_sum_range (fun t => F (t+1) - F t) d, sum_range_sub, hloop, sub_self]
  obtain ⟨R,hR,hz⟩ := bfRankCore g hsum
  let V := univ \ R
  have freeze (S : Finset (Fin d)) (hs : S ⊆ V) (n : ℕ) (hn : n ≤ d) : F n S = F 0 S := by
    have hz' : ∀ i, g i S = 0 := by
      apply hz S
      intro i hi
      exact sub_nonneg.mpr (hmono i S fun h => (mem_sdiff.mp (hs h)).2 hi)
    induction n with
    | zero => rfl
    | succ k ih =>
      have ek : F (k+1) S - F k S = 0 := hz' ⟨k,hn⟩
      exact (sub_eq_zero.mp ek).trans (ih (by omega))
  have hcost : (V.card : ℝ) ≤ F 0 V - F 0 ∅ := by
    have hb := prefix_two_sparse_subset_telescope V (F 0) (fun _ => 1) (by
      intro i hi S T hd he
      have hs : S ⊆ V.erase i := by rw [← he]; exact subset_union_left
      have ht : T ⊆ V.erase i := by rw [← he]; exact subset_union_right
      have ni : i ∉ S := fun h => (mem_erase.mp (hs h)).1 rfl
      have nj : i ∉ T := fun h => (mem_erase.mp (ht h)).1 rfl
      have sV := hs.trans (erase_subset i V)
      have tV := ht.trans (erase_subset i V)
      have hh := hpair i S T hd ni nj
      rw [freeze (insert i S) (insert_subset hi sV) _ i.isLt,
          freeze (insert i T) (insert_subset hi tV) _ i.isLt,
          freeze S sV _ i.isLt.le, freeze T tV _ i.isLt.le] at hh
      simpa using hh)
    simpa using hb
  have card : (V.card : ℝ) + R.card = d := by
    exact_mod_cast (show V.card + R.card = d by
      rw [show V = univ \ R from rfl, card_sdiff_add_card_eq_card (subset_univ R),
        card_univ, Fintype.card_fin])
  have cap : F 0 V ≤ C * ((R.card : ℝ) + 1) := hcap R
  have hr : (R.card : ℝ) ≤ 2 * (Module.finrank ℝ (Submodule.span ℝ (Set.range g)) : ℝ) := by
    exact_mod_cast hR
  change (d : ℝ) ≤ C + 2 * (C + 1) * (Module.finrank ℝ (Submodule.span ℝ (Set.range g)) : ℝ)
  linarith only [card, cap, h0, hcost, mul_le_mul_of_nonneg_left hr (show 0 ≤ C+1 by linarith)]
