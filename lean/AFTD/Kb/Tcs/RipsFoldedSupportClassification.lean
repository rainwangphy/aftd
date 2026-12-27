import AFTD.Prelude

/-!
# rips_folded_support_classification

Topic: combinatorics   Node: d83978466eda

Provenance: helper lemma. Proposed here for OP-4251. See state/campaigns/hypercube_rips_top_parity_basis/support.md.

Consider a family of labelings by masks on a folded cube with at least three coordinates. Assume the root is empty, neighbors have Hamming distance at most one and each non-root site can change without changing the others. If singleton labels s and t differ, every even label is empty or their union, and every odd label is s or t. The pair consists of small masks, with both nonempty only at even dimension. Every folded labeling fitting these choices and realizing both singleton labels occurs on this cube.
-/

section
open scoped symmDiff
namespace RipsProp
open Finset
variable {J : Type*} [DecidableEq J]

/-- A family of supported labelings of the folded cube. Changing one site
changes both representatives of the site simultaneously. -/
structure Family (A : Finset J) (Ω : (Finset J → Finset J) → Prop) : Prop where
  zero : ∀ f, Ω f → f ∅ = ∅
  mirror : ∀ f, Ω f → ∀ T ⊆ A, f (A \ T) = f T
  edge : ∀ f, Ω f → ∀ T ⊆ A, ∀ i ∈ T, (f T ∆ f (T.erase i)).card ≤ 1
  move : ∀ f, Ω f → ∀ T ⊆ A, T.Nonempty → T ≠ A →
    ∃ g, Ω g ∧ g T ≠ f T ∧ ∀ U ⊆ A, U ≠ T → U ≠ A \ T → g U = f U

def fits (s t T x : Finset J) : Prop :=
  if Even T.card then x = ∅ ∨ x = s ∪ t else x = s ∨ x = t

structure Product (A s t : Finset J) : Prop where
  ne : s ≠ t
  left : s.card ≤ 1
  right : t.card ≤ 1
  parity : s = ∅ ∨ t = ∅ ∨ Even A.card

variable {A T U s t x y : Finset J} {Ω : (Finset J → Finset J) → Prop}
  {f g : Finset J → Finset J} {i j k : J}

@[simp] lemma fits_singleton : fits s t {i} x ↔ x = s ∨ x = t := by
  simp [fits]

lemma fits_two (hx : fits s t T x) (hy : fits s t T y) (hne : x ≠ y)
    {z : Finset J} (hz : fits s t T z) : z = x ∨ z = y := by
  unfold fits at *
  split at hx <;> rename_i he
  · rw [if_pos he] at hy hz
    grind
  · rw [if_neg he] at hy hz
    grind

private lemma small_eq_of_mem (hs : s.card ≤ 1) (hi : i ∈ s) : s = {i} := by
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
    (by simpa only [card_singleton] using hs)).symm

private lemma small_sub (hx : x ≠ ∅) (hs : s.card ≤ 1) (h : (x ∆ s).card ≤ 1) :
    s ⊆ x := by
  intro i hi
  by_contra ho
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hx
  have hj' : j ∉ s := fun hj' => ho ((card_le_one_iff.mp hs hj' hi) ▸ hj)
  exact ho ((card_le_one_iff.mp h (mem_symmDiff.mpr (.inl ⟨hj,hj'⟩))
    (mem_symmDiff.mpr (.inr ⟨hi,ho⟩))) ▸ hj)

private lemma from_odd (hst : s ≠ t) (hs : s.card ≤ 1) (ht : t.card ≤ 1)
    (hx : (x ∆ s).card ≤ 1) (hy : (x ∆ t).card ≤ 1) : x = ∅ ∨ x = s ∪ t := by
  by_cases he : x = ∅
  · exact Or.inl he
  right
  refine Subset.antisymm ?_ (union_subset (small_sub he hs hx) (small_sub he ht hy))
  intro i hi
  by_contra ho
  rw [mem_union] at ho
  obtain ⟨j,hj⟩ := symmDiff_nonempty.mpr hst
  rcases mem_symmDiff.mp hj with hj | hj
  · have he' := card_le_one_iff.mp hy
      (mem_symmDiff.mpr (.inl ⟨small_sub he hs hx hj.1,hj.2⟩))
      (mem_symmDiff.mpr (.inl ⟨hi,fun h => ho (.inr h)⟩))
    exact ho (.inl (he' ▸ hj.1))
  · have he' := card_le_one_iff.mp hx
      (mem_symmDiff.mpr (.inl ⟨small_sub he ht hy hj.1,hj.2⟩))
      (mem_symmDiff.mpr (.inl ⟨hi,fun h => ho (.inl h)⟩))
    exact ho (.inr (he' ▸ hj.1))

private lemma from_even (hst : s ≠ t) (hs : s.card ≤ 1) (ht : t.card ≤ 1)
    (hx : (x ∆ ∅).card ≤ 1) (hy : (x ∆ (s ∪ t)).card ≤ 1) : x = s ∨ x = t := by
  have h1 : x.card ≤ 1 := by simpa [Finset.symmDiff_def] using hx
  have h2 : s ∪ t ≠ ∅ := by
    intro he
    obtain ⟨i,hi⟩ := symmDiff_nonempty.mpr hst
    exact notMem_empty i (he ▸ symmDiff_subset_union hi)
  rw [symmDiff_comm] at hy
  by_cases he : x = ∅
  · rw [he] at hy ⊢
    have h3 : (s ∪ t).card ≤ 1 := by simpa [Finset.symmDiff_def] using hy
    by_cases h4 : s = ∅
    · exact .inl h4.symm
    right
    by_contra h5
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h4
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr (Ne.symm h5)
    have hij := card_le_one_iff.mp h3 (mem_union.mpr (Or.inl hi)) (mem_union.mpr (Or.inr hj))
    exact hst ((small_eq_of_mem hs hi).trans (by rw [hij,← small_eq_of_mem ht hj]))
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  rcases mem_union.mp (small_sub h2 h1 hy hi) with hi'|hi'
  · exact .inl ((small_eq_of_mem h1 hi).trans (small_eq_of_mem hs hi').symm)
  · exact .inr ((small_eq_of_mem h1 hi).trans (small_eq_of_mem ht hi').symm)

private lemma both_dist (hx : x = s ∨ x = t) (hy : y = s ∨ y = t) (hne : x ≠ y)
    {z : Finset J} (h1 : (z ∆ x).card ≤ 1) (h2 : (z ∆ y).card ≤ 1) :
    (z ∆ s).card ≤ 1 ∧ (z ∆ t).card ≤ 1 := by
  rcases hx with rfl|rfl <;> rcases hy with h|h <;> grind

lemma Family.single (H : Family A Ω) (hf : Ω f) (hi : i ∈ A) : (f {i}).card ≤ 1 := by
  have h := H.edge f hf _ (singleton_subset_iff.mpr hi) i (mem_singleton_self _)
  simpa [H.zero f hf,Finset.symmDiff_def] using h

private lemma Family.two (H : Family A Ω) (hf : Ω f) (hi : i ∈ A) (hj : j ∈ A)
    (hd : f {i} ≠ f {j}) :
    f {i,j} = ∅ ∨ f {i,j} = f {i} ∪ f {j} := by
  have hij : i ≠ j := by intro he; exact hd (by rw [he])
  have hsub : ({i,j} : Finset J) ⊆ A := insert_subset hi (singleton_subset_iff.mpr hj)
  have h1 := H.edge f hf _ hsub i (mem_insert_self ..)
  have h2 := H.edge f hf _ hsub j (by simp)
  apply from_odd hd (H.single hf hi) (H.single hf hj)
  · simpa [erase_insert_of_ne hij] using h2
  · simpa [erase_insert (show i ∉ ({j} : Finset J) by simpa using hij)] using h1

/-- Whenever two singletons have different labels, the label of each triple
containing them belongs to that pair. Vary the intervening doubleton. -/
private lemma Family.three (H : Family A Ω) (hA : 3 ≤ A.card) (hf : Ω f)
    (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) (hki : k ≠ i) (hkj : k ≠ j)
    (hd : f {i} ≠ f {j}) :
    f (insert k {i,j}) = f {i} ∨ f (insert k {i,j}) = f {j} := by
  have hij : i ≠ j := by intro he; exact hd (by rw [he])
  have hsub : ({i,j} : Finset J) ⊆ A := insert_subset hi (singleton_subset_iff.mpr hj)
  have hc := card_pair hij
  obtain ⟨g,hg,hm,hfix⟩ := H.move f hf _ hsub (by simp) (by
    intro he
    rw [he] at hc
    omega)
  have hi' : g {i} = f {i} := hfix _ (singleton_subset_iff.mpr hi)
    (by intro he; have := congrArg card he; rw [card_singleton,hc] at this; omega)
    (by intro he; exact (mem_sdiff.mp (he ▸ mem_singleton_self i : i ∈ A \ {i,j})).2
          (mem_insert_self ..))
  have hj' : g {j} = f {j} := hfix _ (singleton_subset_iff.mpr hj)
    (by intro he; have := congrArg card he; rw [card_singleton,hc] at this; omega)
    (by intro he; exact (mem_sdiff.mp (he ▸ mem_singleton_self j : j ∈ A \ {i,j})).2
          (by simp))
  have h0 : k ∉ ({i,j} : Finset J) := by simp [hki,hkj]
  have h3 := insert_subset hk hsub
  have h3' := hfix _ h3
    (by intro he; exact h0 (he ▸ mem_insert_self ..))
    (by intro he
        have hmem : i ∈ insert k ({i,j} : Finset J) := by simp
        rw [he] at hmem
        exact (mem_sdiff.mp hmem).2 (by simp))
  have h1 := H.edge f hf _ h3 k (mem_insert_self ..)
  have h2 := H.edge g hg _ h3 k (mem_insert_self ..)
  rw [h3',erase_insert h0] at h2
  rw [erase_insert h0] at h1
  have ht := H.two hg hi hj (by rw [hi',hj']; exact hd)
  rw [hi',hj'] at ht
  obtain ⟨h4,h5⟩ := both_dist ht (H.two hf hi hj hd) hm h2 h1
  exact from_even hd (H.single hf hi) (H.single hf hj) h4 h5

lemma Family.all_single (H : Family A Ω) (hA : 3 ≤ A.card) (hf : Ω f)
    (hi : i ∈ A) (hj : j ∈ A) (hd : f {i} ≠ f {j}) (hk : k ∈ A) :
    f {k} = f {i} ∨ f {k} = f {j} := by
  by_contra ho
  push Not at ho
  have hki : k ≠ i := by intro he; exact ho.1 (by rw [he])
  have hkj : k ≠ j := by intro he; exact ho.2 (by rw [he])
  have hij : i ≠ j := by intro he; exact hd (by rw [he])
  have h1 := H.three hA hf hi hj hk hki hkj hd
  have h2 := H.three hA hf hk hj hi hki.symm hij ho.2
  have h3 := H.three hA hf hk hi hj hkj.symm hij.symm ho.1
  rw [Finset.insert_comm i k] at h2
  rw [Finset.insert_comm j k, Finset.pair_comm j i] at h3
  grind

end RipsProp

open scoped symmDiff
namespace RipsProp
open Finset
variable {J : Type*} [DecidableEq J] {A T U s t x y : Finset J}
  {Ω : (Finset J → Finset J) → Prop} {f g : Finset J → Finset J} {i j k : J}

structure Both (A : Finset J) (f : Finset J → Finset J) (s t : Finset J) : Prop where
  ne : s ≠ t
  first : ∃ i ∈ A, f {i} = s
  second : ∃ j ∈ A, f {j} = t

lemma Family.both_single (H : Family A Ω) (hA : 3 ≤ A.card) (hf : Ω f)
    (hb : Both A f s t) (hi : i ∈ A) : f {i} = s ∨ f {i} = t := by
  obtain ⟨hne,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩⟩ := hb
  exact H.all_single hA hf hu hv hne hi

lemma Family.both_card (H : Family A Ω) (hf : Ω f) (hb : Both A f s t) :
    s.card ≤ 1 ∧ t.card ≤ 1 := by
  obtain ⟨_,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩⟩ := hb
  exact ⟨H.single hf hu, H.single hf hv⟩

private lemma Both.keep (hb : Both A f s t)
    (he : ∀ i ∈ A, ∃ j ∈ A, g {j} = f {i}) : Both A g s t := by
  obtain ⟨hne,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩⟩ := hb
  exact ⟨hne,he u hu,he v hv⟩

/-- Change one singleton whose label is also represented at another singleton. -/
lemma Family.flip_single (H : Family A Ω) (hA : 3 ≤ A.card) (hf : Ω f)
    (hb : Both A f s t) (hi : i ∈ A) (hj : j ∈ A) (hne : j ≠ i) (he : f {j} = f {i}) :
    ∃ g, Ω g ∧ Both A g s t ∧ g {i} ≠ f {i} ∧
      (∀ k ∈ A, k ≠ i → g {k} = f {k}) ∧
      ∀ U ⊆ A, U ≠ {i} → U ≠ A \ {i} → g U = f U := by
  have hs := singleton_subset_iff.mpr hi
  obtain ⟨g,hg,hm,hfix⟩ := H.move f hf _ hs (singleton_nonempty _)
    (by intro h; rw [← h,card_singleton] at hA; omega)
  have keep (k : J) (hk : k ∈ A) (hk' : k ≠ i) : g {k} = f {k} := by
    refine hfix _ (singleton_subset_iff.mpr hk) (by simpa using hk') ?_
    intro e
    have hc := congrArg card e
    rw [card_singleton, card_sdiff_of_subset hs, card_singleton] at hc
    omega
  refine ⟨g,hg,hb.keep ?_,hm,keep,hfix⟩
  intro k hk
  by_cases h : k = i
  · subst k
    exact ⟨j,hj,(keep j hj hne).trans he⟩
  · exact ⟨k,hk,keep k hk h⟩

lemma Family.flip_inner (H : Family A Ω) (hf : Ω f)
    (hb : Both A f s t) (hT : T ⊆ A) (h1 : 2 ≤ T.card) (h2 : T.card + 2 ≤ A.card) :
    ∃ g, Ω g ∧ Both A g s t ∧ g T ≠ f T ∧ (∀ k ∈ A, g {k} = f {k}) ∧
      ∀ U ⊆ A, U ≠ T → U ≠ A \ T → g U = f U := by
  obtain ⟨g,hg,hm,hfix⟩ := H.move f hf _ hT (card_pos.mp (by omega))
    (by intro he; rw [he] at h2; omega)
  have keep (k : J) (hk : k ∈ A) : g {k} = f {k} := by
    refine hfix _ (singleton_subset_iff.mpr hk) ?_ ?_
    · intro he
      have hc := congrArg card he
      rw [card_singleton] at hc
      omega
    · intro he
      have hc := congrArg card he
      rw [card_singleton, card_sdiff_of_subset hT] at hc
      omega
  exact ⟨g,hg,hb.keep (fun k hk => ⟨k,hk,keep k hk⟩),hm,keep,hfix⟩

private lemma Family.diff_two (H : Family A Ω) (hA : 3 ≤ A.card) (hf : Ω f)
    (hb : Both A f s t) (hi : i ∈ A) (hj : j ∈ A) (hd : f {i} ≠ f {j}) :
    f {i,j} = ∅ ∨ f {i,j} = s ∪ t := by
  have h1 := H.both_single hA hf hb hi
  have h2 := H.both_single hA hf hb hj
  have he : f {i} ∪ f {j} = s ∪ t := by
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2
    · exact False.elim (hd (h1.trans h2.symm))
    · rw [h1,h2]
    · rw [h1,h2,union_comm]
    · exact False.elim (hd (h1.trans h2.symm))
  rw [← he]
  exact H.two hf hi hj hd

lemma Family.all_two (H : Family A Ω) (hA : 3 ≤ A.card) (hf : Ω f)
    (hb : Both A f s t) (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) :
    f {i,j} = ∅ ∨ f {i,j} = s ∪ t := by
  by_cases he : f {i} = f {j}
  · obtain ⟨g,hg,hbg,hm,hkeep,hfix⟩ := H.flip_single hA hf hb hi hj hne.symm he.symm
    have h2 := H.diff_two hA hg hbg hi hj (by rw [hkeep j hj hne.symm, ← he]; exact hm)
    have h3 := hfix _ (insert_subset hi (singleton_subset_iff.mpr hj))
      (by intro e; have hc := congrArg card e; rw [card_pair hne,card_singleton] at hc; omega)
      (by intro e
          have h : i ∈ ({i,j} : Finset J) := by simp
          rw [e] at h
          exact (mem_sdiff.mp h).2 (mem_singleton_self _))
    rw [h3] at h2
    exact h2
  exact H.diff_two hA hf hb hi hj he

private lemma step_fits (hne : s ≠ t) (hs : s.card ≤ 1) (ht : t.card ≤ 1)
    (hc : T.card = U.card + 1) (hx : fits s t U x) (hy : fits s t U y) (hd : x ≠ y)
    {z : Finset J} (h1 : (z ∆ x).card ≤ 1) (h2 : (z ∆ y).card ≤ 1) :
    fits s t T z := by
  unfold fits at *
  have hpar : Even T.card ↔ ¬Even U.card := by rw [hc,Nat.even_add_one]
  by_cases he : Even U.card
  · rw [if_pos he] at hx hy
    rw [if_neg (show ¬Even T.card from fun h => (hpar.mp h) he)]
    obtain ⟨hp,hq⟩ := both_dist hx hy hd h1 h2
    exact from_even hne hs ht hp hq
  · rw [if_neg he] at hx hy
    rw [if_pos (hpar.mpr he)]
    obtain ⟨hp,hq⟩ := both_dist hx hy hd h1 h2
    exact from_odd hne hs ht hp hq

private lemma Family.fit_proper (H : Family A Ω) (hA : 3 ≤ A.card) (hf : Ω f)
    (hb : Both A f s t) (hT : T ⊆ A) (hT' : T ≠ A) : fits s t T (f T) := by
  induction T using Finset.strongInductionOn generalizing f with
  | _ T ih =>
    by_cases h0 : T.card = 0
    · rw [card_eq_zero.mp h0,H.zero f hf]
      simp [fits]
    by_cases h1 : T.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h1
      exact fits_singleton.mpr (H.both_single hA hf hb (singleton_subset_iff.mp hT))
    by_cases h2 : T.card = 2
    · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h2
      unfold fits
      rw [h2, if_pos even_two]
      exact H.all_two hA hf hb (hT (mem_insert_self ..)) (hT (by simp)) hij
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
    have hu : T.erase i ⊆ A := (erase_subset i T).trans hT
    have hc := card_erase_add_one hi
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT,hT'⟩)
    obtain ⟨g,hg,hbg,hm,_,hfix⟩ := H.flip_inner hf hb hu (by omega) (by omega)
    have hf' := hfix _ hT
      (by intro he; exact notMem_erase i T (he ▸ hi))
      (by intro he
          obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (T.erase i).card by omega)
          have hj' := erase_subset i T hj
          rw [he] at hj'
          exact (mem_sdiff.mp hj').2 hj)
    have hne : T.erase i ≠ A := by intro he; rw [he] at hc; omega
    have h1' := H.edge f hf _ hT i hi
    have h2' := H.edge g hg _ hT i hi
    rw [hf'] at h2'
    obtain ⟨hs,ht⟩ := H.both_card hf hb
    exact step_fits hb.ne hs ht hc.symm
      (ih _ (erase_ssubset hi) hg hbg hu hne)
      (ih _ (erase_ssubset hi) hf hb hu hne) hm h2' h1'

lemma Family.fit_all (H : Family A Ω) (hA : 3 ≤ A.card) (hf : Ω f)
    (hb : Both A f s t) (hT : T ⊆ A) : fits s t T (f T) := by
  by_cases he : T = A
  · subst T
    have hz := H.mirror f hf ∅ (empty_subset _)
    rw [sdiff_empty, H.zero f hf] at hz
    -- At the full set, odd cardinality forces an empty singleton label.
    unfold fits
    rw [hz]
    split
    · exact .inl rfl
    · rename_i ho
      obtain ⟨i,hi,hsi⟩ := hb.first
      have hs := singleton_subset_iff.mpr hi
      have hcard := card_sdiff_of_subset hs
      rw [card_singleton] at hcard
      have hs' := H.fit_proper hA hf hb (T := A \ {i}) sdiff_subset (by
        intro e
        rw [e] at hcard
        omega)
      have he : Even (A \ {i}).card := by
        rw [Nat.even_iff] at ho ⊢
        omega
      unfold fits at hs'
      rw [if_pos he,H.mirror f hf _ hs,hsi] at hs'
      rcases hs' with h|h
      · exact .inl h.symm
      · by_cases h0 : t = ∅
        · exact .inr h0.symm
        obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr h0
        have hj' : j ∈ s := by rw [h]; exact mem_union.mpr (Or.inr hj)
        have hc := H.both_card hf hb
        exact False.elim (hb.ne ((small_eq_of_mem hc.1 hj').trans (small_eq_of_mem hc.2 hj).symm))
  exact Family.fit_proper H hA hf hb hT he

end RipsProp

namespace RipsProp
open Finset
variable {J : Type*} [DecidableEq J] {A s t : Finset J}
  {Ω : (Finset J → Finset J) → Prop} {f : Finset J → Finset J} {i j : J}

theorem Family.classify (H : Family A Ω) (hA : 3 ≤ A.card) (hf : Ω f)
    (hi : i ∈ A) (hj : j ∈ A) (hij : f {i} ≠ f {j}) :
    Product A (f {i}) (f {j}) ∧ ∀ T ⊆ A, fits (f {i}) (f {j}) T (f T) := by
  have hb : Both A f (f {i}) (f {j}) := ⟨hij,⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩
  refine ⟨⟨hij,H.single hf hi,H.single hf hj,?_⟩,fun T hT => H.fit_all hA hf hb hT⟩
  by_cases he : Even A.card
  · exact .inr (.inr he)
  have hz := H.mirror f hf ∅ (empty_subset _)
  rw [sdiff_empty,H.zero f hf] at hz
  have hp := H.fit_all hA hf hb (Subset.refl A)
  unfold fits at hp
  rw [if_neg he,hz] at hp
  exact hp.elim (fun h => .inl h.symm) (fun h => .inr (.inl h.symm))

end RipsProp

namespace RipsProp
open Finset
variable {J : Type*} [DecidableEq J] {A s t : Finset J}
  {Ω : (Finset J → Finset J) → Prop} {f g : Finset J → Finset J}

/-- A nonconstant two-valued word differing from its nonconstant target
can be changed toward it at a position whose current label occurs twice. -/
private lemma Family.duplicated (H : Family A Ω) (hA : 3 ≤ A.card) (hf : Ω f)
    (hb : Both A f s t) (hg : Both A g s t)
    (hd : ∃ i ∈ A, f {i} ≠ g {i}) :
    ∃ i ∈ A, ∃ j ∈ A, j ≠ i ∧ f {j} = f {i} ∧ f {i} ≠ g {i} := by
  obtain ⟨i,hi,hi'⟩ := hd
  by_cases hc : ∃ k ∈ A, k ≠ i ∧ f {k} = f {i}
  · obtain ⟨k,hk,hne,he⟩ := hc
    exact ⟨i,hi,k,hk,hne,he,hi'⟩
  have hi0 := H.both_single hA hf hb hi
  have hj0 : ∃ j ∈ A, g {j} = f {i} := by
    rcases hi0 with hi0|hi0
    · rw [hi0]
      exact hg.first
    · rw [hi0]
      exact hg.second
  obtain ⟨j,hj,hj'⟩ := hj0
  have hji : j ≠ i := by intro he; subst j; exact hi' hj'.symm
  have hsub := insert_subset hi (singleton_subset_iff.mpr hj)
  have hcard := card_sdiff_of_subset hsub
  rw [card_pair hji.symm] at hcard
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (A \ {i,j}).card by omega)
  obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
  have hki : k ≠ i := by intro he; exact hk' (by simp [he])
  have hkj : k ≠ j := by intro he; exact hk' (by simp [he])
  have h1 : f {j} ≠ f {i} := fun h => hc ⟨j,hj,hji,h⟩
  have h2 : f {k} ≠ f {i} := fun h => hc ⟨k,hk,hki,h⟩
  have h3 := H.both_single hA hf hb hj
  have h4 := H.both_single hA hf hb hk
  refine ⟨j,hj,k,hk,hkj,?_,by rw [hj']; exact h1⟩
  grind

private lemma Family.match_singles (H : Family A Ω) (hA : 3 ≤ A.card) (hf : Ω f)
    (hb : Both A f s t) (hg : Both A g s t)
    (hfit : ∀ T ⊆ A, fits s t T (g T)) :
    ∃ h, Ω h ∧ Both A h s t ∧ ∀ i ∈ A, h {i} = g {i} := by
  suffices hh : ∀ D : Finset J, ∀ u, Ω u → Both A u s t →
      (∀ i ∈ A, u {i} ≠ g {i} → i ∈ D) →
      ∃ h, Ω h ∧ Both A h s t ∧ ∀ i ∈ A, h {i} = g {i} from
    hh A f hf hb (fun _ hi _ => hi)
  intro D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro u hu hbu hs
    by_cases hd : ∃ i ∈ A, u {i} ≠ g {i}
    · obtain ⟨i,hi,j,hj,hji,he,hd'⟩ := H.duplicated hA hu hbu hg hd
      obtain ⟨v,hv,hbv,hm,hfix,_⟩ := H.flip_single hA hu hbu hi hj hji he
      have hsub := singleton_subset_iff.mpr hi
      have hnew := (fits_two (H.fit_all hA hv hbv hsub) (H.fit_all hA hu hbu hsub)
        hm (hfit _ hsub)).resolve_right hd'.symm
      refine ih (D.erase i) (erase_ssubset (hs i hi hd')) v hv hbv ?_
      intro k hk hk'
      have hki : k ≠ i := by intro he'; subst k; exact hk' hnew.symm
      exact mem_erase.mpr ⟨hki,hs k hk (by rw [← hfix k hk hki]; exact hk')⟩
    · exact ⟨u,hu,hbu,fun i hi => Classical.byContradiction fun he => hd ⟨i,hi,he⟩⟩

/-- A represented pair gives every nonconstant choice of its singleton
labels and, independently, all allowed choices at the remaining sites. -/
theorem Family.reach (H : Family A Ω) (hA : 3 ≤ A.card) (hf : Ω f)
    (hb : Both A f s t) (hg : Both A g s t) (h0 : g ∅ = ∅)
    (hmir : ∀ T ⊆ A, g (A \ T) = g T) (hfit : ∀ T ⊆ A, fits s t T (g T)) :
    ∃ h, Ω h ∧ ∀ T ⊆ A, h T = g T := by
  obtain ⟨u,hu,hbu,hs⟩ := H.match_singles hA hf hb hg hfit
  have aux : ∀ D ⊆ A.powerset,
      ∃ v, Ω v ∧ Both A v s t ∧ (∀ i ∈ A, v {i} = g {i}) ∧ ∀ T ∈ D, v T = g T := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨u,hu,hbu,hs,by simp⟩
    | @insert T D hnot ih =>
      intro hsub
      have ht := mem_powerset.mp (hsub (mem_insert_self ..))
      obtain ⟨v,hv,hbv,hvs,hvd⟩ := ih ((subset_insert T D).trans hsub)
      by_cases he : v T = g T
      · refine ⟨v,hv,hbv,hvs,?_⟩
        intro S hS
        rcases mem_insert.mp hS with rfl|hS
        · exact he
        · exact hvd S hS
      have hsmall : ∀ S ⊆ A, S.card ≤ 1 → v S = g S := by
        intro S hS hc
        by_cases hz : S.card = 0
        · rw [card_eq_zero.mp hz,H.zero v hv,h0]
        obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
        exact hvs i (singleton_subset_iff.mp hS)
      have h1 : 2 ≤ T.card := by
        by_contra ho
        exact he (hsmall T ht (by omega))
      have h2 : T.card + 2 ≤ A.card := by
        by_contra ho
        have hh := hsmall (A \ T) sdiff_subset (by rw [card_sdiff_of_subset ht]; omega)
        rw [H.mirror v hv _ ht,hmir _ ht] at hh
        exact he hh
      obtain ⟨w,hw,hbw,hm,hfix,hkeep⟩ := H.flip_inner hv hbv ht h1 h2
      have hnew := (fits_two (H.fit_all hA hw hbw ht) (H.fit_all hA hv hbv ht) hm
        (hfit _ ht)).resolve_right (Ne.symm he)
      refine ⟨w,hw,hbw,fun i hi => (hfix i hi).trans (hvs i hi),?_⟩
      intro S hS
      by_cases he' : S = T
      · subst S
        exact hnew.symm
      by_cases hc : S = A \ T
      · subst S
        rw [H.mirror w hw _ ht,hmir _ ht,hnew]
      exact (hkeep S (mem_powerset.mp (hsub hS)) he' hc).trans
        (hvd S ((mem_insert.mp hS).resolve_left he'))
  obtain ⟨v,hv,_,_,hvd⟩ := aux A.powerset (Subset.refl _)
  exact ⟨v,hv,fun T ht => hvd T (mem_powerset.mpr ht)⟩

end RipsProp

namespace RipsProp
open Finset
variable {J : Type*} [DecidableEq J] {A : Finset J}
  {Ω : (Finset J → Finset J) → Prop} {f : Finset J → Finset J}

lemma Family.has_mixed (H : Family A Ω) (hA : 3 ≤ A.card) (hf : Ω f) :
    ∃ g, Ω g ∧ ∃ i ∈ A, ∃ j ∈ A, g {i} ≠ g {j} := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < A.card by omega)
  by_cases he : f {i} = f {j}
  · have hs := singleton_subset_iff.mpr hi
    obtain ⟨g,hg,hm,hfix⟩ := H.move f hf _ hs (singleton_nonempty _)
      (by intro h; rw [← h,card_singleton] at hA; omega)
    have hh := hfix _ (singleton_subset_iff.mpr hj) (by simpa using hij.symm) (by
      intro h
      have hc := congrArg card h
      rw [card_singleton,card_sdiff_of_subset hs,card_singleton] at hc
      omega)
    exact ⟨g,hg,i,hi,j,hj,by rw [hh,← he]; exact hm⟩
  exact ⟨f,hf,i,hi,j,hj,he⟩

end RipsProp
end

open RipsProp in
open scoped symmDiff in
theorem rips_folded_support_classification {J : Type*} [DecidableEq J] {A : Finset J}
    {Ω : (Finset J → Finset J) → Prop} {f : Finset J → Finset J} {i j : J}
    (H : Family A Ω) (hA : 3 ≤ A.card) (hf : Ω f) (hi : i ∈ A) (hj : j ∈ A)
    (hij : f {i} ≠ f {j}) :
    Product A (f {i}) (f {j}) ∧ (∀ T ⊆ A, fits (f {i}) (f {j}) T (f T)) ∧
    ∀ g : Finset J → Finset J, Both A g (f {i}) (f {j}) → g ∅ = ∅ →
      (∀ T ⊆ A, g (A \ T) = g T) → (∀ T ⊆ A, fits (f {i}) (f {j}) T (g T)) →
      ∃ h, Ω h ∧ ∀ T ⊆ A, h T = g T := by
  obtain ⟨hp,hfit⟩ := H.classify hA hf hi hj hij
  exact ⟨hp,hfit,fun _ => H.reach hA hf ⟨hij,⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩⟩
