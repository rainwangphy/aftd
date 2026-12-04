import AFTD.Prelude

/-!
# support_choice_fiber_card

Topic: combinatorics   Node: 21d33af6d2ad

Provenance: helper lemma. Finite support-cover counting toward arXiv:2612.00371, Conjecture 8.2.

The number of finite color sets containing exactly one permitted color for each index in a finite support set is the product of the sizes of the permitted color classes.
-/

set_option maxHeartbeats 3000000

open Finset

noncomputable def support_choice_set {K C : Type*} [DecidableEq K] [DecidableEq C]
    (T : Finset K) (f : ∀ i ∈ T, C) : Finset (K × C) :=
  T.attach.image (fun i => (i.val, f i.val i.property))

lemma support_choice_set_mem {K C : Type*} [DecidableEq K] [DecidableEq C]
    (T : Finset K) (f : ∀ i ∈ T, C) (i : K) (c : C) :
    (i,c) ∈ support_choice_set T f ↔ ∃ h : i ∈ T, f i h = c := by
  constructor
  · intro hh
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hh
    have hai : a.val = i := congrArg Prod.fst ha
    have hac : f a.val a.property = c := congrArg Prod.snd ha
    subst i
    exact ⟨a.property, hac⟩
  · rintro ⟨hi, hc⟩
    apply Finset.mem_image.mpr
    exact ⟨⟨i,hi⟩, Finset.mem_attach _ _, Prod.ext rfl hc⟩

noncomputable def support_choice_fiber {K C : Type*} [Fintype K] [Fintype C]
    [DecidableEq K] [DecidableEq C] (T : Finset K) (valid : K → Finset C) : Finset (Finset (K × C)) :=
  Finset.univ.filter (fun X => X.image Prod.fst = T ∧
    (∀ z ∈ X, z.2 ∈ valid z.1) ∧
    (∀ a ∈ X, ∀ b ∈ X, a.1 = b.1 → a = b))

theorem support_choice_fiber_card {K C : Type*} [Fintype K] [Fintype C]
    [DecidableEq K] [DecidableEq C] (T : Finset K) (valid : K → Finset C) :
    (support_choice_fiber T valid).card = ∏ i ∈ T, (valid i).card := by
  classical
  rw [← Finset.card_pi T valid]
  symm
  apply Finset.card_bij (fun f _ => support_choice_set T f)
  · intro f hf
    simp only [support_choice_fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    have hfvalid := Finset.mem_pi.mp hf
    refine ⟨?_, ?_, ?_⟩
    · ext i
      constructor
      · intro hi
        obtain ⟨⟨j,c⟩, hj, heq⟩ := Finset.mem_image.mp hi
        dsimp at heq
        subst j
        exact (support_choice_set_mem T f i c).mp hj |>.choose
      · intro hi
        exact Finset.mem_image.mpr ⟨(i, f i hi), (support_choice_set_mem T f i _).mpr ⟨hi,rfl⟩, rfl⟩
    · rintro ⟨i,c⟩ hc
      obtain ⟨hi, rfl⟩ := (support_choice_set_mem T f i c).mp hc
      exact hfvalid i hi
    · rintro ⟨i,c⟩ hc ⟨j,d⟩ hd hij
      dsimp at hij
      subst j
      obtain ⟨hi, hfc⟩ := (support_choice_set_mem T f i c).mp hc
      obtain ⟨hj, hfd⟩ := (support_choice_set_mem T f i d).mp hd
      have hcd : c = d := hfc.symm.trans hfd
      exact Prod.ext rfl hcd
  · intro f hf g hg heq
    funext i hi
    have hmem : (i, f i hi) ∈ support_choice_set T g := by
      rw [← heq]
      exact (support_choice_set_mem T f i _).mpr ⟨hi,rfl⟩
    obtain ⟨hi', h⟩ := (support_choice_set_mem T g i _).mp hmem
    exact h.symm
  · intro X hX
    simp only [support_choice_fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hX
    obtain ⟨himage, hvalid, hinj⟩ := hX
    have exists_color (i : K) (hi : i ∈ T) : ∃ c : C, (i,c) ∈ X := by
      have himem : i ∈ X.image Prod.fst := by rw [himage]; exact hi
      obtain ⟨⟨j,c⟩, hc, heq⟩ := Finset.mem_image.mp himem
      dsimp at heq
      subst j
      exact ⟨c,hc⟩
    let f : ∀ i ∈ T, C := fun i hi => Classical.choose (exists_color i hi)
    have hfmem (i : K) (hi : i ∈ T) : (i, f i hi) ∈ X := Classical.choose_spec (exists_color i hi)
    refine ⟨f, Finset.mem_pi.mpr ?_, ?_⟩
    · intro i hi
      exact hvalid (i, f i hi) (hfmem i hi)
    · ext ⟨i,c⟩
      constructor
      · intro h
        obtain ⟨hi, hc⟩ := (support_choice_set_mem T f i c).mp h
        rw [← hc]
        exact hfmem i hi
      · intro h
        have hi : i ∈ T := by rw [← himage]; exact Finset.mem_image.mpr ⟨(i,c),h,rfl⟩
        have heq := hinj (i, f i hi) (hfmem i hi) (i,c) h rfl
        have hc : f i hi = c := congrArg Prod.snd heq
        exact (support_choice_set_mem T f i c).mpr ⟨hi,hc⟩
