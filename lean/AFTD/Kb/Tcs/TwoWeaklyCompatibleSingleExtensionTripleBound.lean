import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F

/-!
# two_weakly_compatible_single_extension_triple_bound

Topic: combinatorics   Node: caf7b5496391

Provenance: helper lemma. Main cut estimate for two_weakly_compatible_split_system_logarithmic_bound, OP-2807. The complementary orientation strengthens the earlier two-block bound in two_weakly_compatible_split_crossing_bound.

Let S be 2-weakly compatible and suppose A has three single-label extensions from a disjoint triple P present as sides of splits from S. If T consists of sides of S in either orientation, all missing at least two elements of P, its size is at most the number of its members contained in A union P, plus twice its trace count on the complement of A, plus four times the product of the block sizes.
-/

namespace OP2807.One
open Finset OP2807.Bridge
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {A B C D P Q U V : Finset (Fin n)}
  {a b c d p q : Fin n}

lemma dual (f : Fan S A P) (h : split_sides_two_weakly_compatible S)
    (hC : Side S C) (hD : Side S D) (ht : C ∩ P = D ∩ P)
    (hmiss : 1 < (P \ C).card) (hp : p ∈ C ∩ Aᶜ) (hp' : p ∈ D)
    (hq : q ∈ C ∩ Aᶜ) (hq' : q ∈ D) (hpq : p ≠ q) :
    C ∩ A ⊆ D ∩ A ∨ D ∩ A ⊆ C ∩ A := by
  by_contra! hn
  obtain ⟨c,hc,hcn⟩ := not_subset.mp hn.1
  obtain ⟨d,hd,hdn⟩ := not_subset.mp hn.2
  obtain ⟨hcC,hcA⟩ := mem_inter.mp hc
  obtain ⟨hdD,hdA⟩ := mem_inter.mp hd
  have hcD : c ∉ D := fun e => hcn (mem_inter.mpr ⟨e,hcA⟩)
  have hdC : d ∉ C := fun e => hdn (mem_inter.mpr ⟨e,hdA⟩)
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hmiss
  obtain ⟨haP,haC⟩ := mem_sdiff.mp ha
  obtain ⟨hbP,hbC⟩ := mem_sdiff.mp hb
  obtain ⟨hpC,hpA⟩ := mem_inter.mp hp
  obtain ⟨hqC,hqA⟩ := mem_inter.mp hq
  have haD : a ∉ D := fun e => haC (mem_inter.mp (ht.symm ▸ (mem_inter.mpr ⟨e,haP⟩ : a ∈ D ∩ P))).1
  have hbD : b ∉ D := fun e => hbC (mem_inter.mp (ht.symm ▸ (mem_inter.mpr ⟨e,hbP⟩ : b ∈ D ∩ P))).1
  refine four h hpq (f.2.2 b hbP).flip (f.2.2 a haP).flip hC hD
    ?_ ?_ hpC hp' ?_ ?_ hqC hq'
    ?_ ?_ haC haD ?_ ?_ hbC hbD ?_ ?_ hcC hcD ?_ ?_ hdC hdD
  all_goals simp [hab,hab.symm,disjoint_left.mp f.2.1.symm haP,
    disjoint_left.mp f.2.1.symm hbP,mem_compl.mp hpA,mem_compl.mp hqA,hcA,hdA,
    ne_of_mem_of_not_mem hpC haC,ne_of_mem_of_not_mem hpC hbC,
    ne_of_mem_of_not_mem hqC haC,ne_of_mem_of_not_mem hqC hbC]

lemma tag (f : Fan S A P) (h : split_sides_two_weakly_compatible S)
    (hC : Side S C) (hmiss : 1 < (P \ C).card)
    (hx : ¬ C ⊆ A ∪ P) (hc : 1 < (C ∩ A).card) :
    ∃ r ∈ P, C ∩ P = {r} := by
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hx
  simp only [mem_union,not_or] at hx'
  have hp := card_pos.mpr (f.blocks h hC ⟨x,hx,hx'⟩ hc)
  have e := card_sdiff_add_card_inter P C
  rw [inter_comm P C,f.1] at e
  obtain ⟨r,hr⟩ := card_eq_one.mp (show (C ∩ P).card = 1 by omega)
  exact ⟨r,(mem_inter.mp (show r ∈ C ∩ P by simp [hr])).2,hr⟩

lemma by_tag (f : Fan S A P) (h : split_sides_two_weakly_compatible S)
    (ht : ∀ C ∈ T, Side S C ∧ 1 < (P \ C).card ∧ ¬ C ⊆ A ∪ P ∧ 1 < (C ∩ A).card)
    (he : ∀ C ∈ T, ∀ D ∈ T, C ∩ P = D ∩ P ∧ (C ∩ A).card = (D ∩ A).card) :
    T.card ≤ Aᶜ.card := by
  classical
  have vert : ∀ C ∈ T, ∀ D ∈ T, C ∩ A = D ∩ A →
      C ∩ Aᶜ ⊆ D ∩ Aᶜ ∨ D ∩ Aᶜ ⊆ C ∩ Aᶜ := by
    intro C hc D hd hv
    obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (ht C hc).2.2.2
    have hp' := (mem_inter.mp (show p ∈ D ∩ A by rwa [← hv])).1
    have hq' := (mem_inter.mp (show q ∈ D ∩ A by rwa [← hv])).1
    exact f.chain h (ht C hc).1 (ht D hd).1 (he C hc D hd).1 (ht C hc).2.1 hp hp' hq hq' hpq
  have fresh : ∀ C ∈ T, ∃ x ∈ (C ∩ Aᶜ) \ P, ∀ D ∈ T, D ∩ A = C ∩ A →
      D ∩ Aᶜ ⊂ C ∩ Aᶜ → x ∉ D := by
    intro C hc
    let R := T.filter fun D => D ∩ A = C ∩ A ∧ D ∩ Aᶜ ⊂ C ∩ Aᶜ
    by_cases hR : R.Nonempty
    · obtain ⟨B,hb,hmax⟩ := exists_max_image R (fun B => (B ∩ Aᶜ).card) hR
      obtain ⟨hbT,hvB,hlt⟩ := mem_filter.mp hb
      obtain ⟨x,hx,hxB⟩ := exists_of_ssubset hlt
      obtain ⟨hxC,hxA⟩ := mem_inter.mp hx
      have hxQ : x ∉ P := by
        intro e
        have v : x ∈ B ∩ P := by rw [← (he C hc B hbT).1]; exact mem_inter.mpr ⟨hxC,e⟩
        exact hxB (mem_inter.mpr ⟨(mem_inter.mp v).1,hxA⟩)
      refine ⟨x,mem_sdiff.mpr ⟨hx,hxQ⟩,?_⟩
      intro D hd hvD hlD hxD
      have hle := hmax D (mem_filter.mpr ⟨hd,hvD,hlD⟩)
      have hsub : D ∩ Aᶜ ⊆ B ∩ Aᶜ := by
        rcases vert D hd B hbT (hvD.trans hvB.symm) with u|u
        · exact u
        · exact (eq_of_subset_of_card_le u hle).symm.subset
      exact hxB (hsub (mem_inter.mpr ⟨hxD,hxA⟩))
    · obtain ⟨x,hx,hx'⟩ := not_subset.mp (ht C hc).2.2.1
      simp only [mem_union,not_or] at hx'
      exact ⟨x,mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx,mem_compl.mpr hx'.1⟩,hx'.2⟩,fun D hd hv hl => (hR ⟨D,mem_filter.mpr ⟨hd,hv,hl⟩⟩).elim⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < P.card by rw [f.1]; decide)
  have : Nonempty (Fin n) := ⟨i⟩
  choose! pick hmem hnew using fresh
  apply card_le_card_of_injOn pick
  · intro C hc
    exact (mem_inter.mp (mem_sdiff.mp (hmem C hc)).1).2
  · intro C hc D hd e
    change C ∈ T at hc
    change D ∈ T at hd
    have hm := hmem C hc
    have hm' : pick C ∈ (D ∩ Aᶜ) \ P := by rw [e]; exact hmem D hd
    obtain ⟨hq,hs⟩ := he C hc D hd
    obtain ⟨x,hx,hx'⟩ := not_subset.mp (ht C hc).2.2.1
    simp only [mem_union,not_or] at hx'
    obtain ⟨y,hy⟩ := f.blocks h (ht C hc).1 ⟨x,hx,hx'⟩ (ht C hc).2.2.2
    have hy' := mem_inter.mp (show y ∈ D ∩ P by rwa [← hq])
    have hyA : y ∈ Aᶜ := mem_compl.mpr (disjoint_left.mp f.2.1.symm hy'.2)
    have hv : C ∩ A = D ∩ A := by
      rcases dual f h (ht C hc).1 (ht D hd).1 hq (ht C hc).2.1
          (mem_sdiff.mp hm).1 (mem_inter.mp (mem_sdiff.mp hm').1).1
          (mem_inter.mpr ⟨(mem_inter.mp hy).1,hyA⟩) hy'.1
          (ne_of_mem_of_not_mem hy'.2 (mem_sdiff.mp hm).2).symm with sub|sub
      · exact eq_of_subset_of_card_le sub hs.ge
      · exact (eq_of_subset_of_card_le sub hs.le).symm
    apply ext_split hv
    rcases vert C hc D hd hv with sub|sub
    · by_contra ne
      exact hnew D hd C hc hv (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
        (by rw [← e]; exact (mem_inter.mp (mem_sdiff.mp hm).1).1)
    · by_contra ne
      exact hnew C hc D hd hv.symm (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm ne⟩)
        (mem_inter.mp (mem_sdiff.mp hm').1).1

lemma thick (f : Fan S A P) (h : split_sides_two_weakly_compatible S)
    (ht : ∀ C ∈ T, Side S C ∧ 1 < (P \ C).card ∧ ¬ C ⊆ A ∪ P ∧ 1 < (C ∩ A).card) :
    T.card ≤ 3 * A.card * Aᶜ.card := by
  classical
  let L := (P.image fun p => ({p} : Finset (Fin n))) ×ˢ range A.card
  let F := fun C : Finset (Fin n) => (C ∩ P,(C ∩ A).card-1)
  have maps : Set.MapsTo F (↑T) (↑L) := by
    intro C hc
    obtain ⟨s,m,z,v⟩ := ht C hc
    obtain ⟨r,hr,e⟩ := tag f h s m z v
    have le : (C ∩ A).card ≤ A.card := card_le_card inter_subset_right
    exact mem_product.mpr ⟨mem_image.mpr ⟨r,hr,e.symm⟩,
      mem_range.mpr (show (C ∩ A).card-1 < A.card by omega)⟩
  rw [card_eq_sum_card_fiberwise maps]
  calc
    _ ≤ ∑ _ ∈ L, Aᶜ.card := by
      apply sum_le_sum
      intro i _
      apply by_tag f h (fun C hc => ht _ (mem_filter.mp hc).1)
      intro C hc D hd
      have eq := (mem_filter.mp hc).2.trans (mem_filter.mp hd).2.symm
      simp only [F,Prod.mk.injEq] at eq
      have h1 := (ht C (mem_filter.mp hc).1).2.2.2
      have h2 := (ht D (mem_filter.mp hd).1).2.2.2
      exact ⟨eq.1,by omega⟩
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,L,card_product,card_range,Nat.cast_id]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_image_le.trans f.1.le))

lemma eq_tag (f : Fan S A P) (e : C ∩ Aᶜ = D ∩ Aᶜ) : C ∩ P = D ∩ P := by
  have sub : P ⊆ Aᶜ := fun _ hp => mem_compl.mpr (disjoint_left.mp f.2.1.symm hp)
  rw [← inter_eq_right.mpr sub,← inter_assoc,← inter_assoc,e]

lemma light (f : Fan S A P) (h : split_sides_two_weakly_compatible S)
    (ht : ∀ C ∈ T, Side S C ∧ 1 < (P \ C).card)
    (he : ∀ C ∈ T, (C ∩ A).card = 1 ∧ 1 < (C ∩ Aᶜ).card) :
    Set.InjOn (fun C => C ∩ Aᶜ) (↑T) := by
  intro C hc D hd e
  change C ∩ Aᶜ = D ∩ Aᶜ at e
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (he C hc).2
  have hp' := (mem_inter.mp (show p ∈ D ∩ Aᶜ by rwa [← e])).1
  have hq' := (mem_inter.mp (show q ∈ D ∩ Aᶜ by rwa [← e])).1
  have ec := (he C hc).1.trans (he D hd).1.symm
  apply ext_split _ e
  rcases dual f h (ht C hc).1 (ht D hd).1 (eq_tag f e) (ht C hc).2
    hp hp' hq hq' hpq with s|s
  · exact eq_of_subset_of_card_le s ec.ge
  · exact (eq_of_subset_of_card_le s ec.le).symm

lemma total (f : Fan S A P) (h : split_sides_two_weakly_compatible S)
    (ht : ∀ C ∈ T, Side S C ∧ 1 < (P \ C).card) :
    T.card ≤ (T.filter fun C => C ⊆ A ∪ P).card +
      2 * (T.image fun C => C ∩ Aᶜ).card + 4 * A.card * Aᶜ.card := by
  classical
  let I := T.filter fun C => C ⊆ A ∪ P
  let G := T.filter fun C => ¬ C ⊆ A ∪ P ∧ 1 < (C ∩ A).card
  let J := T.filter fun C => (C ∩ A).card = 1 ∧ 1 < (C ∩ Aᶜ).card
  let B := T.image fun C => C ∩ Aᶜ
  let R := (A ×ˢ Aᶜ).image fun z => ({z.1,z.2} : Finset (Fin n))
  have hg : G.card ≤ 3 * A.card * Aᶜ.card := by
    refine thick f h ?_
    intro C hc
    obtain ⟨hcT,z,v⟩ := mem_filter.mp hc
    exact ⟨(ht C hcT).1,(ht C hcT).2,z,v⟩
  have hj : J.card ≤ B.card := by
    exact card_le_card_of_injOn (fun C => C ∩ Aᶜ)
      (fun _ hc => mem_image_of_mem _ (mem_filter.mp hc).1)
      (light f h (T := J) (fun _ hc => ht _ (mem_filter.mp hc).1)
        (fun _ hc => (mem_filter.mp hc).2))
  have hr : R.card ≤ A.card * Aᶜ.card := card_image_le.trans (card_product _ _).le
  have cover : T ⊆ (I ∪ G) ∪ (J ∪ (B ∪ R)) := by
    intro C hc
    by_cases z : C ⊆ A ∪ P
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hc,z⟩))
    by_cases v : 1 < (C ∩ A).card
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hc,z,v⟩))
    apply mem_union_right
    by_cases y : (C ∩ A).card = 0
    · suffices e : C ∩ Aᶜ = C from
        mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨C,hc,e⟩))
      apply inter_eq_left.mpr
      intro x hx
      exact mem_compl.mpr fun ha =>
        (card_pos.mpr (show (C ∩ A).Nonempty from ⟨x,mem_inter.mpr ⟨hx,ha⟩⟩)).ne' y
    have one : (C ∩ A).card = 1 := by omega
    by_cases z' : 1 < (C ∩ Aᶜ).card
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,one,z'⟩)
    apply mem_union_right
    apply mem_union_right
    obtain ⟨a,ha⟩ := card_eq_one.mp one
    obtain ⟨b,hb,hb'⟩ := not_subset.mp z
    have hbA := mem_compl.mpr (show b ∉ A from fun e => hb' (mem_union_left _ e))
    have ha' := mem_inter.mp (show a ∈ C ∩ A by rw [ha]; simp)
    refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha'.2,hbA⟩,?_⟩
    change ({a,b} : Finset (Fin n)) = C
    ext x
    simp only [mem_insert,mem_singleton]
    constructor
    · rintro (rfl|rfl)
      · exact ha'.1
      · exact hb
    · intro hx
      by_cases t : x ∈ A
      · exact Or.inl (mem_singleton.mp (show x ∈ ({a} : Finset _) by
          rw [← ha]; exact mem_inter.mpr ⟨hx,t⟩))
      · exact Or.inr (card_le_one.mp (not_lt.mp z') x (mem_inter.mpr ⟨hx,mem_compl.mpr t⟩)
          b (mem_inter.mpr ⟨hb,hbA⟩))
  calc
    T.card ≤ (I.card + G.card) + (J.card + (B.card + R.card)) :=
      (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _)
        ((card_union_le _ _).trans (Nat.add_le_add le_rfl (card_union_le _ _)))))
    _ ≤ I.card + 2 * B.card + 4 * A.card * Aᶜ.card := by nlinarith only [hg,hj,hr]

end OP2807.One

theorem two_weakly_compatible_single_extension_triple_bound {n : ℕ}
    (S T : Finset (Finset (Fin n))) (A P : Finset (Fin n))
    (h : split_sides_two_weakly_compatible S) (hp : P.card = 3) (hd : Disjoint A P)
    (hf : ∀ x ∈ P, insert x A ∈ S ∨ (insert x A)ᶜ ∈ S)
    (ht : ∀ C ∈ T, (C ∈ S ∨ Cᶜ ∈ S) ∧ 1 < (P \ C).card) :
    T.card ≤ (T.filter fun C => C ⊆ A ∪ P).card +
      2 * (T.image fun C => C ∩ Aᶜ).card + 4 * A.card * Aᶜ.card := by
  exact OP2807.One.total ⟨hp,hd,hf⟩ h ht
