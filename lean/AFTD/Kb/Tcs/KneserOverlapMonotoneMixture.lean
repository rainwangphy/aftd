import AFTD.Prelude
import AFTD.Kb.Tcs.KneserTailSectionMixture

/-!
# kneser_overlap_monotone_mixture

Topic: combinatorics   Node: 6fe8a642cca6

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Fixed section weights from the projection of kneser_overlap_prefix_energy.

On the ranks of Fin m prescribe any cross-intersection constraints E and any upward inclusion constraints L between sections, including at equal ranks. An upward constraint from i to j means that every set of rank r(j) containing a member of section i belongs to section j. For any such system of uniform sections there is a finite equal-weight mixture preserving the vector of section sizes in expectation, in which every outcome satisfies both systems of constraints, fixes each originally empty or full section pointwise, and every section is empty, a star on a common prescribed point, or full. All ranks are at most m.
-/

namespace KneserDual
open Finset
open scoped FinsetFamily

theorem complete {m a : ℕ} (ha : a ≤ m) (B D : Finset (Finset (Fin m)))
    (hd : (D : Set (Finset (Fin m))).Sized (m-a))
    (hc : ∀ X ∈ B, ∀ Y ∈ D, ¬Disjoint X Y) :
    Dᶜˢ ⊆ powersetCard a univ \ B := by
  intro Z hz
  have e := hd (mem_compls.mp hz)
  rw [card_compl,Fintype.card_fin] at e
  have z := card_le_univ Z
  rw [Fintype.card_fin] at z
  exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by omega⟩,
    fun h => hc Z h _ (mem_compls.mp hz) disjoint_compl_right⟩

end KneserDual

open Finset in
open scoped FinsetFamily in
theorem kneser_overlap_monotone_mixture {ι : Type*} {m : ℕ} (p : Fin m)
    (E L : ι → ι → Prop) (r : ι → ℕ) (F : ι → Finset (Finset (Fin m)))
    (hr : ∀ i, r i ≤ m)
    (hf : ∀ i, (F i : Set (Finset (Fin m))).Sized (r i))
    (hc : ∀ i j, E i j → ∀ X ∈ F i, ∀ Y ∈ F j, ¬Disjoint X Y)
    (hl : ∀ i j, L i j → ∀ X ∈ F i, ∀ Y : Finset (Fin m), Y.card = r j → X ⊆ Y → Y ∈ F j) :
    ∃ (M : ℕ) (G : ℕ → ι → Finset (Finset (Fin m))), 0 < M ∧
      (∀ t < M, ∀ i, G t i = ∅ ∨
        G t i = (powersetCard (r i) univ).filter (fun X => p ∈ X) ∨
        G t i = powersetCard (r i) univ) ∧
      (∀ t < M, ∀ i j, E i j → ∀ X ∈ G t i, ∀ Y ∈ G t j, ¬Disjoint X Y) ∧
      (∀ t < M, ∀ i j, L i j → ∀ X ∈ G t i, ∀ Y : Finset (Fin m),
        Y.card = r j → X ⊆ Y → Y ∈ G t j) ∧
      (∀ t < M, ∀ i, (F i = ∅ ∨ F i = powersetCard (r i) univ) → G t i = F i) ∧
      ∀ i, ∑ t ∈ range M, (G t i).card = M * (F i).card := by
  classical
  let U (i : ι) := powersetCard (r i) (univ : Finset (Fin m))
  have sub (i : ι) : F i ⊆ U i :=
    fun X h => mem_powersetCard.mpr ⟨subset_univ _,hf i h⟩
  let B (a : ι × Bool) := if a.2 then (U a.1 \ F a.1)ᶜˢ else F a.1
  let q (a : ι × Bool) := if a.2 then m-r a.1 else r a.1
  let C (a b : ι × Bool) := ∀ X ∈ B a, ∀ Y ∈ B b, ¬Disjoint X Y
  have sz (a : ι × Bool) : (B a : Set (Finset (Fin m))).Sized (q a) := by
    rcases a with ⟨i,_|_⟩
    · exact hf i
    · have h : (↑(U i \ F i) : Set (Finset (Fin m))).Sized (r i) :=
        fun X hx => (mem_powersetCard.mp (mem_sdiff.mp hx).1).2
      change (↑(U i \ F i)ᶜˢ : Set (Finset (Fin m))).Sized (m-r i)
      simpa using h.compls
  have edges (i j : ι) (l : i=j ∨ L i j) : C (i,false) (j,true) := by
    change ∀ X ∈ F i, ∀ Y ∈ (U j \ F j)ᶜˢ, ¬Disjoint X Y
    intro X hx Y hy xy
    obtain ⟨hu,hno⟩ := mem_sdiff.mp (mem_compls.mp hy)
    have he := (mem_powersetCard.mp hu).2
    have inc : X ⊆ Yᶜ := fun z hz => mem_compl.mpr (disjoint_left.mp xy hz)
    apply hno
    rcases l with rfl|l
    · rw [← eq_of_subset_of_card_le inc (by rw [he,hf _ hx])]
      exact hx
    exact hl i j l X hx _ he inc
  obtain ⟨M,A,pm,shape,cross,av⟩ :=
    kneser_tail_section_mixture p C q B sz (fun _ _ h => h)
  let G (t : ℕ) (i : ι) := A t (i,false)
  let D (t : ℕ) (i : ι) := A t (i,true)
  have bound (t : ℕ) (ht : t < M) (a : ι × Bool) :
      A t a ⊆ powersetCard (q a) univ := by
    rcases shape t ht a with e|e|e <;> rw [e]
    · exact empty_subset _
    · exact filter_subset _ _
  have gs (t : ℕ) (ht : t < M) (i : ι) : G t i ⊆ U i := bound t ht (i,false)
  have ds (t : ℕ) (ht : t < M) (i : ι) :
      (D t i)ᶜˢ ⊆ U i \ G t i :=
    KneserDual.complete (hr i) (G t i) (D t i)
      (fun _ h => (mem_powersetCard.mp (bound t ht (i,true) h)).2)
      (cross t ht _ _ (edges i i (.inl rfl)))
  have ga (i : ι) : ∑ t ∈ range M, (G t i).card = M * (F i).card := av (i,false)
  have tight (t : ℕ) (ht : t < M) (i : ι) : (D t i)ᶜˢ = U i \ G t i := by
    have le (u : ℕ) (hu : u ∈ range M) :
        (D u i).card + (G u i).card ≤ (U i).card := by
      have h := card_le_card (ds u (mem_range.mp hu) i)
      rw [card_compls,card_sdiff_of_subset (gs u (mem_range.mp hu) i)] at h
      have := card_le_card (gs u (mem_range.mp hu) i)
      omega
    have da : ∑ u ∈ range M, (D u i).card = M * ((U i \ F i)ᶜˢ).card := av (i,true)
    have e : (∑ u ∈ range M, ((D u i).card + (G u i).card)) =
        ∑ _u ∈ range M, (U i).card := by
      rw [sum_add_distrib,da,ga,card_compls,← mul_add,card_sdiff_of_subset (sub i),
        Nat.sub_add_cancel (card_le_card (sub i)),sum_const,card_range,smul_eq_mul]
    have h := (sum_eq_sum_iff_of_le le).mp e t (mem_range.mpr ht)
    apply eq_of_subset_of_card_le (ds t ht i)
    rw [card_sdiff_of_subset (gs t ht i),card_compls]
    omega
  refine ⟨M,G,pm,fun t ht i => shape t ht (i,false),
    fun t ht i j hij => cross t ht (i,false) (j,false) (hc i j hij),?_,?_,ga⟩
  · intro t ht i j l X hx Y hy xy
    by_contra no
    have w : Y ∈ (D t j)ᶜˢ := by
      rw [tight t ht j]
      exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hy⟩,no⟩
    exact cross t ht _ _ (edges i j (.inr l)) X hx _ (mem_compls.mp w)
      (disjoint_of_subset_left xy disjoint_compl_right)
  intro t ht i e
  rcases e with e|e
  · have l (u : ℕ) (_ : u ∈ range M) : 0 ≤ (G u i).card := Nat.zero_le _
    have h : (∑ _u ∈ range M, (0 : ℕ)) = ∑ u ∈ range M, (G u i).card := by
      rw [ga,e]; simp
    exact (card_eq_zero.mp ((sum_eq_sum_iff_of_le l).mp h t (mem_range.mpr ht)).symm).trans e.symm
  · have l (u : ℕ) (hu : u ∈ range M) : (G u i).card ≤ (U i).card :=
      card_le_card (gs u (mem_range.mp hu) i)
    have h : (∑ u ∈ range M, (G u i).card) = ∑ _u ∈ range M, (U i).card := by
      rw [ga,e,sum_const,card_range,smul_eq_mul]
    exact (eq_of_subset_of_card_le (gs t ht i)
      ((sum_eq_sum_iff_of_le l).mp h t (mem_range.mpr ht)).ge).trans e.symm
