import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F

/-!
# two_weakly_compatible_split_crossing_bound

Topic: combinatorics   Node: dbf971148372

Provenance: original. Related work: OP-2807, arXiv:2612.01710 §6 and arXiv:2608.23275 §§3–5. This bounds the crossing contribution at a partition admitting three one-label extensions on each side.

Let S be any finite family of subsets of Fin n representing a 2-weakly compatible split system, allowing both sides of a split in the family. Let A be a subset of Fin n. Let P be a three-element subset of the complement of A and Q a three-element subset of A. For every x in P, assume that A with x added or its complement belongs to S, and for every y in Q that the complement of A with y added or the complement of that enlarged set belongs to S. At most 130 times the size of A times the size of its complement members C of S have neither C nor its complement contained in either A union P or the complement of A union Q.
-/

namespace OP2807.Bridge
open Finset
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {A B C D P Q U V : Finset (Fin n)}
  {a b c d p q : Fin n}

def Side (S : Finset (Finset (Fin n))) (C : Finset (Fin n)) : Prop := C ∈ S ∨ Cᶜ ∈ S

lemma Side.flip (h : Side S C) : Side S Cᶜ := by
  unfold Side at *
  rw [compl_compl]
  exact h.symm

lemma Side.witness (h : Side S C) (hp : p ∈ C) (hq : q ∈ C) (ha : a ∈ C)
    (hb : b ∉ C) (hc : c ∉ C) (hd : d ∉ C) {W : Finset (Fin n)}
    (hw : ∀ x ∈ W, x = a ∨ x = b ∨ x = c ∨ x = d) :
    ∃ Z ∈ S, (p ∈ Z ↔ q ∈ Z) ∧ ∀ x ∈ W, (x ∈ Z ↔ p ∈ Z) ↔ x = a := by
  have h₁ : b ≠ a := ne_of_mem_of_not_mem ha hb |>.symm
  have h₂ : c ≠ a := ne_of_mem_of_not_mem ha hc |>.symm
  have h₃ : d ≠ a := ne_of_mem_of_not_mem ha hd |>.symm
  have he : ∀ x ∈ W, (x ∈ C ↔ x = a) := by
    intro x hx
    rcases hw x hx with rfl | rfl | rfl | rfl <;> simp [h₁,h₂,h₃,ha,hb,hc,hd]
  rcases h with h|h
  · exact ⟨C,h,iff_of_true hp hq,fun x hx => by simpa [hp] using he x hx⟩
  · refine ⟨Cᶜ,h,by simp [hp,hq],fun x hx => ?_⟩
    simpa [hp] using he x hx

lemma four (h : split_sides_two_weakly_compatible S) (hne : p ≠ q)
    (hA : Side S A) (hB : Side S B) (hC : Side S C) (hD : Side S D)
    (pa : p ∈ A) (pb : p ∈ B) (pc : p ∈ C) (pd : p ∈ D)
    (qa : q ∈ A) (qb : q ∈ B) (qc : q ∈ C) (qd : q ∈ D)
    (aa : a ∈ A) (ab : a ∉ B) (ac : a ∉ C) (ad : a ∉ D)
    (ba : b ∉ A) (bb : b ∈ B) (bc : b ∉ C) (bd : b ∉ D)
    (ca : c ∉ A) (cb : c ∉ B) (cc : c ∈ C) (cd : c ∉ D)
    (da : d ∉ A) (db : d ∉ B) (dc : d ∉ C) (dd : d ∈ D) : False := by
  have hab := ne_of_mem_of_not_mem aa ba
  have hac := ne_of_mem_of_not_mem aa ca
  have had := ne_of_mem_of_not_mem aa da
  have hbc := ne_of_mem_of_not_mem bb cb
  have hbd := ne_of_mem_of_not_mem bb db
  have hcd := ne_of_mem_of_not_mem cc dc
  refine h ⟨p,q,{a,b,c,d},hne,?_,?_,?_,?_⟩
  · simp [ne_of_mem_of_not_mem pb ab,ne_of_mem_of_not_mem pa ba,
      ne_of_mem_of_not_mem pa ca,ne_of_mem_of_not_mem pa da]
  · simp [ne_of_mem_of_not_mem qb ab,ne_of_mem_of_not_mem qa ba,
      ne_of_mem_of_not_mem qa ca,ne_of_mem_of_not_mem qa da]
  · simp [hab,hac,had,hbc,hbd,hcd]
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · apply hA.witness pa qa aa ba ca da
      simp
    · apply hB.witness pb qb bb ab cb db
      simp [or_left_comm,or_comm]
    · apply hC.witness pc qc cc ac bc dc
      simp [or_left_comm,or_comm]
    · apply hD.witness pd qd dd ad bd cd
      simp [or_left_comm,or_comm]

def Fan (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) : Prop :=
  P.card = 3 ∧ Disjoint A P ∧ ∀ x ∈ P, Side S (insert x A)

lemma Fan.blocks (f : Fan S A P) (h : split_sides_two_weakly_compatible S)
    (hC : Side S C) (hC0 : ∃ x ∈ C, x ∉ A ∧ x ∉ P)
    (hbig : 1 < (C ∩ A).card) : (C ∩ P).Nonempty := by
  by_contra hn
  have hcut : ∀ z ∈ P, z ∉ C := fun z hz h' => hn ⟨z,mem_inter.mpr ⟨h',hz⟩⟩
  have haway : ∀ z ∈ P, z ∉ A := fun z hz => disjoint_left.mp f.2.1.symm hz
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp hbig
  obtain ⟨hpC,hpA⟩ := mem_inter.mp hp
  obtain ⟨hqC,hqA⟩ := mem_inter.mp hq
  obtain ⟨d,hd,hdA,hdP⟩ := hC0
  obtain ⟨a,b,c,hab,hac,hbc,hP⟩ := card_eq_three.mp f.1
  have ha : a ∈ P := by simp [hP]
  have hb : b ∈ P := by simp [hP]
  have hc : c ∈ P := by simp [hP]
  refine four h hpq (f.2.2 a ha) (f.2.2 b hb) (f.2.2 c hc) hC
    (mem_insert_of_mem hpA) (mem_insert_of_mem hpA) (mem_insert_of_mem hpA) hpC
    (mem_insert_of_mem hqA) (mem_insert_of_mem hqA) (mem_insert_of_mem hqA) hqC
    (mem_insert_self _ _) ?_ ?_ (hcut a ha)
    ?_ (mem_insert_self _ _) ?_ (hcut b hb)
    ?_ ?_ (mem_insert_self _ _) (hcut c hc)
    ?_ ?_ ?_ hd
  all_goals simp [hab,hab.symm,hac,hac.symm,hbc,hbc.symm,haway a ha,haway b hb,
    haway c hc,hdA,(ne_of_mem_of_not_mem ha hdP).symm,
    (ne_of_mem_of_not_mem hb hdP).symm,(ne_of_mem_of_not_mem hc hdP).symm]

lemma Fan.chain (f : Fan S A P) (h : split_sides_two_weakly_compatible S)
    (hC : Side S C) (hD : Side S D) (ht : C ∩ P = D ∩ P)
    (hmiss : 1 < (P \ C).card) (hp : p ∈ C ∩ A) (hp' : p ∈ D)
    (hq : q ∈ C ∩ A) (hq' : q ∈ D) (hpq : p ≠ q) :
    C ∩ Aᶜ ⊆ D ∩ Aᶜ ∨ D ∩ Aᶜ ⊆ C ∩ Aᶜ := by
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
  refine four h hpq (f.2.2 a haP) (f.2.2 b hbP) hC hD
    (mem_insert_of_mem hpA) (mem_insert_of_mem hpA) hpC hp'
    (mem_insert_of_mem hqA) (mem_insert_of_mem hqA) hqC hq'
    (mem_insert_self _ _) ?_ haC haD ?_ (mem_insert_self _ _) hbC hbD
    ?_ ?_ hcC hcD ?_ ?_ hdC hdD
  all_goals simp [hab,hab.symm,disjoint_left.mp f.2.1.symm haP,
    disjoint_left.mp f.2.1.symm hbP,mem_compl.mp hcA,mem_compl.mp hdA,
    ne_of_mem_of_not_mem hcC haC,ne_of_mem_of_not_mem hcC hbC,
    ne_of_mem_of_not_mem hdD haD,ne_of_mem_of_not_mem hdD hbD]

lemma missing (hc : P.card = 3) (C : Finset (Fin n)) :
    1 < (P \ C).card ∨ 1 < (P \ Cᶜ).card := by
  have e := card_sdiff_add_card_inter P C
  rw [sdiff_eq_inter_compl P Cᶜ,compl_compl]
  omega

lemma same_co (h : C ∩ Q = D ∩ Q) : Cᶜ ∩ Q = Dᶜ ∩ Q := by
  ext z
  by_cases e : z ∈ Q
  · have u : z ∈ C ↔ z ∈ D := by
      simpa [e] using (show z ∈ C ∩ Q ↔ z ∈ D ∩ Q by rw [h])
    simp [e,u]
  · simp [e]

lemma flip_le (h : Cᶜ ∩ A ⊆ Dᶜ ∩ A) : D ∩ A ⊆ C ∩ A := by
  intro x hx
  obtain ⟨hxD,hxA⟩ := mem_inter.mp hx
  refine mem_inter.mpr ⟨?_,hxA⟩
  by_contra e
  exact (mem_compl.mp (mem_inter.mp (h (mem_inter.mpr ⟨mem_compl.mpr e,hxA⟩))).1) hxD

lemma Fan.vertical (f : Fan S Aᶜ Q) (h : split_sides_two_weakly_compatible S)
    (hC : Side S C) (hD : Side S D) (ht : C ∩ Q = D ∩ Q)
    (he : C ∩ Aᶜ = D ∩ Aᶜ)
    (h1 : 1 < (C ∩ Aᶜ).card) (h2 : 1 < (Cᶜ ∩ Aᶜ).card) :
    C ∩ A ⊆ D ∩ A ∨ D ∩ A ⊆ C ∩ A := by
  rcases missing f.1 C with hmiss|hmiss
  · obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp h1
    have hp' := (mem_inter.mp (show p ∈ D ∩ Aᶜ by rwa [← he])).1
    have hq' := (mem_inter.mp (show q ∈ D ∩ Aᶜ by rwa [← he])).1
    simpa only [compl_compl] using f.chain h hC hD ht hmiss hp hp' hq hq' hpq
  · obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp h2
    have hp' := (mem_inter.mp (show p ∈ Dᶜ ∩ Aᶜ by rwa [← same_co he])).1
    have hq' := (mem_inter.mp (show q ∈ Dᶜ ∩ Aᶜ by rwa [← same_co he])).1
    have hr := f.chain h hC.flip hD.flip (same_co ht) hmiss hp hp' hq hq' hpq
    rw [compl_compl] at hr
    exact (hr.imp flip_le flip_le).symm

lemma ext_split (ha : C ∩ A = D ∩ A) (hb : C ∩ Aᶜ = D ∩ Aᶜ) : C = D := by
  ext x
  by_cases hx : x ∈ A
  · simpa [hx] using (show x ∈ C ∩ A ↔ x ∈ D ∩ A by rw [ha])
  · simpa [hx] using (show x ∈ C ∩ Aᶜ ↔ x ∈ D ∩ Aᶜ by rw [hb])

def Deep (A P Q C : Finset (Fin n)) : Prop :=
  1 < (C ∩ Aᶜ).card ∧ 1 < (Cᶜ ∩ Aᶜ).card ∧
  (C ∩ Q).Nonempty ∧ 1 < (P \ C).card ∧ ((C ∩ A) \ Q).Nonempty

lemma pack_class (f : Fan S A P) (g : Fan S Aᶜ Q)
    (h : split_sides_two_weakly_compatible S)
    (ht : ∀ C ∈ T, Side S C ∧ Deep A P Q C)
    (he : ∀ C ∈ T, ∀ D ∈ T, C ∩ P = D ∩ P ∧ C ∩ Q = D ∩ Q ∧
      (C ∩ Aᶜ).card = (D ∩ Aᶜ).card) :
    T.card ≤ A.card := by
  classical
  have vert : ∀ C ∈ T, ∀ D ∈ T, C ∩ Aᶜ = D ∩ Aᶜ →
      C ∩ A ⊆ D ∩ A ∨ D ∩ A ⊆ C ∩ A := by
    intro C hc D hd hv
    exact g.vertical h (ht C hc).1 (ht D hd).1 (he C hc D hd).2.1 hv
      (ht C hc).2.1 (ht C hc).2.2.1
  have fresh : ∀ C ∈ T, ∃ x ∈ (C ∩ A) \ Q, ∀ D ∈ T, D ∩ Aᶜ = C ∩ Aᶜ →
      D ∩ A ⊂ C ∩ A → x ∉ D := by
    intro C hc
    let R := T.filter fun D => D ∩ Aᶜ = C ∩ Aᶜ ∧ D ∩ A ⊂ C ∩ A
    by_cases hR : R.Nonempty
    · obtain ⟨B,hb,hmax⟩ := exists_max_image R (fun B => (B ∩ A).card) hR
      obtain ⟨hbT,hvB,hlt⟩ := mem_filter.mp hb
      obtain ⟨x,hx,hxB⟩ := exists_of_ssubset hlt
      obtain ⟨hxC,hxA⟩ := mem_inter.mp hx
      have hxQ : x ∉ Q := by
        intro e
        have v : x ∈ B ∩ Q := by rw [← (he C hc B hbT).2.1]; exact mem_inter.mpr ⟨hxC,e⟩
        exact hxB (mem_inter.mpr ⟨(mem_inter.mp v).1,hxA⟩)
      refine ⟨x,mem_sdiff.mpr ⟨hx,hxQ⟩,?_⟩
      intro D hd hvD hlD hxD
      have hle := hmax D (mem_filter.mpr ⟨hd,hvD,hlD⟩)
      have hsub : D ∩ A ⊆ B ∩ A := by
        rcases vert D hd B hbT (hvD.trans hvB.symm) with u|u
        · exact u
        · exact (eq_of_subset_of_card_le u hle).symm.subset
      exact hxB (hsub (mem_inter.mpr ⟨hxD,hxA⟩))
    · obtain ⟨x,hx⟩ := (ht C hc).2.2.2.2.2
      exact ⟨x,hx,fun D hd hv hl => (hR ⟨D,mem_filter.mpr ⟨hd,hv,hl⟩⟩).elim⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < P.card by rw [f.1]; decide)
  haveI : Nonempty (Fin n) := ⟨i⟩
  choose! pick hmem hnew using fresh
  apply card_le_card_of_injOn pick
  · intro C hc
    exact (mem_inter.mp (mem_sdiff.mp (hmem C hc)).1).2
  · intro C hc D hd e
    change C ∈ T at hc
    change D ∈ T at hd
    have hm := hmem C hc
    have hm' : pick C ∈ (D ∩ A) \ Q := by rw [e]; exact hmem D hd
    obtain ⟨hp,hq,hs⟩ := he C hc D hd
    obtain ⟨y,hy⟩ := (ht C hc).2.2.2.1
    have hy' := mem_inter.mp (show y ∈ D ∩ Q by rwa [← hq])
    have hyA : y ∈ A := not_not.mp (fun v =>
      disjoint_left.mp g.2.1 (mem_compl.mpr v) hy'.2)
    have hv : C ∩ Aᶜ = D ∩ Aᶜ := by
      rcases f.chain h (ht C hc).1 (ht D hd).1 hp (ht C hc).2.2.2.2.1
          (mem_sdiff.mp hm).1 (mem_inter.mp (mem_sdiff.mp hm').1).1
          (mem_inter.mpr ⟨(mem_inter.mp hy).1,hyA⟩) hy'.1
          (ne_of_mem_of_not_mem hy'.2 (mem_sdiff.mp hm).2).symm with sub|sub
      · exact eq_of_subset_of_card_le sub hs.ge
      · exact (eq_of_subset_of_card_le sub hs.le).symm
    apply ext_split _ hv
    rcases vert C hc D hd hv with sub|sub
    · by_contra ne
      exact hnew D hd C hc hv (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
        (by rw [← e]; exact (mem_inter.mp (mem_sdiff.mp hm).1).1)
    · by_contra ne
      exact hnew C hc D hd hv.symm (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm ne⟩)
        (mem_inter.mp (mem_sdiff.mp hm').1).1

lemma pack (f : Fan S A P) (g : Fan S Aᶜ Q)
    (h : split_sides_two_weakly_compatible S)
    (ht : ∀ C ∈ T, Side S C ∧ Deep A P Q C) :
    T.card ≤ 64 * A.card * Aᶜ.card := by
  classical
  let F := fun (C : Finset (Fin n)) => (C ∩ P,C ∩ Q,(C ∩ Aᶜ).card - 1)
  let L := P.powerset ×ˢ (Q.powerset ×ˢ range Aᶜ.card)
  have maps : Set.MapsTo F (↑T) (↑L) := by
    intro C hc
    have h1 := (ht C hc).2.1
    have h2 : (C ∩ Aᶜ).card ≤ Aᶜ.card := card_le_card inter_subset_right
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_range.mpr
        (show (C ∩ Aᶜ).card - 1 < Aᶜ.card by omega)⟩⟩
  rw [card_eq_sum_card_fiberwise maps]
  calc
    _ ≤ ∑ _ ∈ L, A.card := by
      apply sum_le_sum
      intro i _
      apply pack_class f g h (fun C hc => ht C (mem_filter.mp hc).1)
      intro C hc D hd
      have eq := (mem_filter.mp hc).2.trans (mem_filter.mp hd).2.symm
      obtain ⟨ep,eq',ec⟩ := (show C ∩ P = D ∩ P ∧ C ∩ Q = D ∩ Q ∧
          (C ∩ Aᶜ).card - 1 = (D ∩ Aᶜ).card - 1 by simpa only [F,Prod.mk.injEq] using eq)
      have h1 := (ht C (mem_filter.mp hc).1).2.1
      have h2 := (ht D (mem_filter.mp hd).1).2.1
      exact ⟨ep,eq',by omega⟩
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      simp only [L,card_product,card_powerset,card_range,f.1,g.1,Nat.cast_id]
      ring

lemma dichotomy (f : Fan S A P) (g : Fan S Aᶜ Q)
    (h : split_sides_two_weakly_compatible S) (hC : Side S C)
    (hu : ¬ C ⊆ A ∪ P) (hv : ¬ C ⊆ Aᶜ ∪ Q) :
    (∃ a ∈ A, ∃ b ∈ Aᶜ, C = {a,b}) ∨
    (1 < (C ∩ Aᶜ).card ∧ (C ∩ Q).Nonempty ∧ ((C ∩ A) \ Q).Nonempty) := by
  obtain ⟨a,ha,ha'⟩ := not_subset.mp hv
  obtain ⟨b,hb,hb'⟩ := not_subset.mp hu
  simp only [mem_union,mem_compl,not_or,not_not] at ha' hb'
  have haA := mem_inter.mpr ⟨ha,ha'.1⟩
  have hbA := mem_inter.mpr ⟨hb,mem_compl.mpr hb'.1⟩
  by_cases hbig : 1 < (C ∩ Aᶜ).card
  · exact Or.inr ⟨hbig,g.blocks h hC ⟨a,ha,by simpa using ha'.1,ha'.2⟩ hbig,
      ⟨a,mem_sdiff.mpr ⟨haA,ha'.2⟩⟩⟩
  · have hsmall := card_le_one.mp (not_lt.mp hbig)
    have hsmall' : (C ∩ A).card ≤ 1 := by
      by_contra! hc
      obtain ⟨z,hz⟩ := f.blocks h hC ⟨b,hb,hb'.1,hb'.2⟩ hc
      obtain ⟨hzC,hzP⟩ := mem_inter.mp hz
      have hzA := mem_compl.mpr (disjoint_left.mp f.2.1.symm hzP)
      exact hb'.2 ((hsmall z (mem_inter.mpr ⟨hzC,hzA⟩) b hbA) ▸ hzP)
    left
    refine ⟨a,ha'.1,b,mem_compl.mpr hb'.1,?_⟩
    ext z
    simp only [mem_insert,mem_singleton]
    constructor
    · intro hz
      by_cases e : z ∈ A
      · exact Or.inl (card_le_one.mp hsmall' z (mem_inter.mpr ⟨hz,e⟩) a haA)
      · exact Or.inr (hsmall z (mem_inter.mpr ⟨hz,mem_compl.mpr e⟩) b hbA)
    · rintro (rfl|rfl) <;> assumption

lemma close (f : Fan S A P) (g : Fan S Aᶜ Q)
    (h : split_sides_two_weakly_compatible S)
    (ht : ∀ C ∈ T, C ∈ S ∧ ¬ C ⊆ A ∪ P ∧ ¬ Cᶜ ⊆ A ∪ P ∧
       ¬ C ⊆ Aᶜ ∪ Q ∧ ¬ Cᶜ ⊆ Aᶜ ∪ Q) :
    T.card ≤ 130 * A.card * Aᶜ.card := by
  classical
  let R := (A ×ˢ Aᶜ).image fun x => ({x.1,x.2} : Finset (Fin n))
  let K := (S ∪ S.image (·ᶜ)).filter (Deep A P Q)
  let L := R ∪ K
  have hm : ∀ C : Finset (Fin n), (∃ a ∈ A, ∃ b ∈ Aᶜ, C = {a,b}) → C ∈ L := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact mem_union_left _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩)
  have cover : T ⊆ L ∪ L.image (·ᶜ) := by
    intro C hc
    obtain ⟨hs,h₁,h₂,h₃,h₄⟩ := ht C hc
    have side : Side S C := Or.inl hs
    have hc' : Cᶜ ∈ L → C ∈ L ∪ L.image (·ᶜ) :=
      fun h' => mem_union_right _ (mem_image.mpr ⟨Cᶜ,h',compl_compl C⟩)
    rcases dichotomy f g h side h₁ h₃ with e|⟨v,q,w⟩
    · exact mem_union_left _ (hm _ e)
    rcases dichotomy f g h side.flip h₂ h₄ with e|⟨v',q',w'⟩
    · exact hc' (hm _ e)
    rcases missing f.1 C with u|u
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨mem_union_left _ hs,v,v',q,u,w⟩))
    · apply hc'
      refine mem_union_right _ (mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ hs),
        v',?_,q',u,w'⟩)
      rwa [compl_compl]
  have hK : K.card ≤ 64 * A.card * Aᶜ.card := by
    refine pack f g h ?_
    intro C hc
    obtain ⟨hc',deep⟩ := mem_filter.mp hc
    refine ⟨?_,deep⟩
    rcases mem_union.mp hc' with u|u
    · exact Or.inl u
    · obtain ⟨B,hb,rfl⟩ := mem_image.mp u
      exact Side.flip (show Side S B from Or.inl hb)
  have hR : R.card ≤ A.card * Aᶜ.card := card_image_le.trans (card_product _ _).le
  have hL := (card_union_le R K).trans (Nat.add_le_add hR hK)
  calc
    T.card ≤ L.card + L.card :=
      (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
    _ ≤ _ := by dsimp [L]; nlinarith

end OP2807.Bridge

theorem two_weakly_compatible_split_crossing_bound {n : ℕ} (S : Finset (Finset (Fin n)))
    (A P Q : Finset (Fin n))
    (h : split_sides_two_weakly_compatible S)
    (hP : P.card = 3) (hQ : Q.card = 3)
    (hp : Disjoint A P) (hq : Disjoint Aᶜ Q)
    (hf : ∀ x ∈ P, insert x A ∈ S ∨ (insert x A)ᶜ ∈ S)
    (hg : ∀ y ∈ Q, insert y Aᶜ ∈ S ∨ (insert y Aᶜ)ᶜ ∈ S) :
    (S.filter fun C => ¬ C ⊆ A ∪ P ∧ ¬ Cᶜ ⊆ A ∪ P ∧
      ¬ C ⊆ Aᶜ ∪ Q ∧ ¬ Cᶜ ⊆ Aᶜ ∪ Q).card ≤ 130 * A.card * Aᶜ.card := by
  exact OP2807.Bridge.close ⟨hP,hp,hf⟩ ⟨hQ,hq,hg⟩ h (fun _ hc => Finset.mem_filter.mp hc)
