import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree
import AFTD.Kb.Tcs.MatroidIndepQueryTreeDepth
import AFTD.Kb.Tcs.MatroidIndepQueryTreeEval
import AFTD.Kb.Tcs.MatroidHiddenDenseBipartitePerfectMatching
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.F

/-!
# matroid_hidden_balanced_bounded_exclusion_adaptive_lower

Topic: algorithms   Node: b2a4ed2e796b

Provenance: helper lemma. Balanced supplied-anchor hidden-class model for OP-1998 (arXiv:2611.23624).

For k≥16 colors, d≥1, and 1≤r≤floor(k/8), any deterministic adaptive raw-query tree that accepts every assignment with d rows of each color and rejects every assignment with a hole, while excluding at most r rows per query, has depth at least d·k·floor(k/8)/(16r). Thus this bounded-exclusion model requires Ω(dk²/r) queries.
-/

private def ds1356_bounded_exclusion_tree (r : ℕ) {k t : ℕ} : MatroidIndepQueryTree (Fin k ⊕ Fin t) → Prop
  | .leaf _ => True
  | .query Q no yes =>
      (Finset.univ.filter fun x : Fin t => Sum.inr x ∉ Q).card ≤ r ∧
      ds1356_bounded_exclusion_tree r no ∧ ds1356_bounded_exclusion_tree r yes

namespace In1391
open Finset

theorem dense_sub {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (U : Finset α) (W : Finset β) (m h : ℕ)
    (hU : U.card = m) (hW : W.card = m) (hm : 2*h ≤ m) (R : α → β → Prop)
    (rows : ∀ u ∈ U, ∃ X : Finset β, X ⊆ W ∧ (∀ w ∈ X, R u w) ∧ m - h ≤ X.card)
    (cols : ∀ w ∈ W, ∃ X : Finset α, X ⊆ U ∧ (∀ u ∈ X, R u w) ∧ m - h ≤ X.card) :
    ∃ φ : α → β, (∀ u ∈ U, φ u ∈ W ∧ R u (φ u)) ∧ Set.InjOn φ U := by
  classical
  obtain ⟨eU⟩ : Nonempty (U ≃ Fin m) := ⟨U.equivFin.trans (finCongr hU)⟩
  obtain ⟨eW⟩ : Nonempty (W ≃ Fin m) := ⟨W.equivFin.trans (finCongr hW)⟩
  have rows' : ∀ i : Fin m, m - h ≤ (univ.filter fun j : Fin m => R (eU.symm i).1 (eW.symm j).1).card := by
    intro i
    obtain ⟨X, hXW, hXR, hc⟩ := rows (eU.symm i).1 (eU.symm i).2
    refine hc.trans ?_
    have hsub : X ⊆ (univ.filter fun j => R (eU.symm i).1 (eW.symm j).1).map
        (eW.symm.toEmbedding.trans (Function.Embedding.subtype _)) := by
      intro w hw
      refine mem_map.mpr ⟨eW ⟨w, hXW hw⟩, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
      exact hXR w hw
    have := card_le_card hsub
    rw [card_map] at this
    exact this
  have cols' : ∀ j : Fin m, m - h ≤ (univ.filter fun i : Fin m => R (eU.symm i).1 (eW.symm j).1).card := by
    intro j
    obtain ⟨X, hXU, hXR, hc⟩ := cols (eW.symm j).1 (eW.symm j).2
    refine hc.trans ?_
    have hsub : X ⊆ (univ.filter fun i => R (eU.symm i).1 (eW.symm j).1).map
        (eU.symm.toEmbedding.trans (Function.Embedding.subtype _)) := by
      intro u hu
      refine mem_map.mpr ⟨eU ⟨u, hXU hu⟩, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
      exact hXR u hu
    have := card_le_card hsub
    rw [card_map] at this
    exact this
  obtain ⟨p, hp⟩ := matroid_hidden_dense_bipartite_perfect_matching m h hm
    (fun i j => R (eU.symm i).1 (eW.symm j).1) rows' cols'
  refine ⟨fun u => if hu : u ∈ U then (eW.symm (p (eU ⟨u,hu⟩))).1 else Classical.arbitrary β, ?_, ?_⟩
  · intro u hu
    simp only [dif_pos hu]
    refine ⟨(eW.symm _).2, ?_⟩
    have := hp (eU ⟨u,hu⟩)
    simpa using this
  · intro u hu u' hu' e
    have hu1 : u ∈ U := hu
    have hu2 : u' ∈ U := hu'
    simp only [dif_pos hu1, dif_pos hu2] at e
    have e1 := eW.symm.injective (Subtype.ext e)
    have e2 := eU.injective (p.injective e1)
    exact congrArg Subtype.val e2

structure St (k d : ℕ) where
  M : Finset (Fin (k*d) × (Fin k × Fin d))
  F : Finset (Fin (k*d) × Fin k)

def rd {k d : ℕ} (F : Finset (Fin (k*d) × Fin k)) (u : Fin (k*d)) : ℕ :=
  (F.filter fun p => p.1 = u).card

def cd {k d : ℕ} (F : Finset (Fin (k*d) × Fin k)) (c : Fin k) : ℕ :=
  (F.filter fun p => p.2 = c).card

structure Inv {k d : ℕ} (h : ℕ) (s : St k d) : Prop where
  inj1 : ∀ u sl sl', (u,sl) ∈ s.M → (u,sl') ∈ s.M → sl = sl'
  inj2 : ∀ u u' sl, (u,sl) ∈ s.M → (u',sl) ∈ s.M → u = u'
  free : ∀ u sl, (u,sl) ∈ s.M → (u,sl.1) ∉ s.F
  paid : ∀ u sl, (u,sl) ∈ s.M → h ≤ rd s.F u ∨ d*h ≤ cd s.F sl.1

def Calm {k d : ℕ} (b : ℕ) (s : St k d) : Prop :=
  (∀ u, (∀ sl, (u,sl) ∉ s.M) → rd s.F u < b) ∧
  (∀ sl : Fin k × Fin d, (∀ u, (u,sl) ∉ s.M) → cd s.F sl.1 < d*b)

def Good {k d : ℕ} (s : St k d) (g : Fin (k*d) → Option (Fin k)) : Prop :=
  (∀ u sl, (u,sl) ∈ s.M → g u = some sl.1) ∧ (∀ u c, g u = some c → (u,c) ∉ s.F)

theorem sum_rd {k d : ℕ} (F : Finset (Fin (k*d) × Fin k)) : ∑ u, rd F u = F.card := by
  unfold rd
  exact (card_eq_sum_card_fiberwise (f := Prod.fst) (s := F) (t := univ) (by intro x _; simp)).symm

theorem sum_cd {k d : ℕ} (F : Finset (Fin (k*d) × Fin k)) : ∑ c, cd F c = F.card := by
  unfold cd
  exact (card_eq_sum_card_fiberwise (f := Prod.snd) (s := F) (t := univ) (by intro x _; simp)).symm

theorem card_M {k d h : ℕ} (s : St k d) (inv : Inv h s) :
    s.M.card * (d*h) ≤ 2*(d*s.F.card) := by
  have h1 : ∑ _p ∈ s.M, (d*h) ≤ ∑ p ∈ s.M, (d * rd s.F p.1 + cd s.F p.2.1) := by
    apply sum_le_sum
    intro p hp
    rcases inv.paid p.1 p.2 hp with q | q
    · have := Nat.mul_le_mul_left d q
      omega
    · omega
  have h2 : ∑ p ∈ s.M, rd s.F p.1 ≤ s.F.card := by
    rw [← sum_rd s.F]
    have e : ∑ p ∈ s.M, rd s.F p.1 = ∑ u ∈ s.M.image Prod.fst, rd s.F u := by
      rw [sum_image]
      intro p hp q hq e
      exact Prod.ext e (inv.inj1 p.1 p.2 q.2 hp (by rw [e]; exact hq))
    rw [e]
    exact sum_le_sum_of_subset (subset_univ _)
  have h3 : ∑ p ∈ s.M, cd s.F p.2.1 ≤ d * s.F.card := by
    have e : ∑ p ∈ s.M, cd s.F p.2.1 = ∑ sl ∈ s.M.image Prod.snd, cd s.F sl.1 := by
      rw [sum_image]
      intro p hp q hq e
      exact Prod.ext (inv.inj2 p.1 q.1 p.2 hp (by rw [e]; exact hq)) e
    rw [e]
    calc ∑ sl ∈ s.M.image Prod.snd, cd s.F sl.1
        ≤ ∑ sl : Fin k × Fin d, cd s.F sl.1 := sum_le_sum_of_subset (subset_univ _)
      _ = ∑ c : Fin k, ∑ _j : Fin d, cd s.F c := Fintype.sum_prod_type _
      _ = d * s.F.card := by simp [← sum_cd s.F, mul_sum]
  have h0 : ∑ _p ∈ s.M, (d*h) = s.M.card * (d*h) := by simp
  rw [h0, sum_add_distrib, ← mul_sum] at h1
  have := Nat.mul_le_mul_left d h2
  linarith

theorem big {k d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (s : St k d) (inv : Inv h s)
    (bud : 2*(d*s.F.card) + d*h*(2*(d*h)) ≤ d*h*(k*d)) : s.M.card + 2*(d*h) ≤ k*d := by
  have dh : 0 < d*h := Nat.mul_pos hd hh
  have c := card_M s inv
  have : (s.M.card + 2*(d*h)) * (d*h) ≤ (k*d)*(d*h) := by nlinarith
  exact Nat.le_of_mul_le_mul_right this dh

theorem fix {k d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) :
    ∀ n (s : St k d), k*d - s.M.card = n → Inv h s → Calm (2*h) s →
      2*(d*s.F.card) + d*h*(2*(d*h)) ≤ d*h*(k*d) →
      ∃ s' : St k d, s'.F = s.F ∧ s.M ⊆ s'.M ∧ Inv h s' ∧ Calm h s' := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hn inv calm bud
  have dh : 0 < d*h := Nat.mul_pos hd hh
  have bg := big hd hh s inv bud
  by_cases c : Calm h s
  · exact ⟨s, rfl, Subset.refl _, inv, c⟩
  have ex : ∃ u sl, (∀ sl', (u,sl') ∉ s.M) ∧ (∀ u', (u',sl) ∉ s.M) ∧ (u,sl.1) ∉ s.F ∧
      (h ≤ rd s.F u ∨ d*h ≤ cd s.F sl.1) := by
    unfold Calm at c
    rw [not_and_or] at c
    rcases c with c | c
    · push Not at c
      obtain ⟨u, hu, hr⟩ := c
      by_contra no
      push Not at no
      have sub : (univ : Finset (Fin k × Fin d)) ⊆ s.M.image Prod.snd ∪
          ((s.F.filter fun p => p.1 = u).image Prod.snd) ×ˢ (univ : Finset (Fin d)) := by
        intro sl _
        by_cases us : ∀ u', (u',sl) ∉ s.M
        · by_cases fb : (u,sl.1) ∈ s.F
          · exact mem_union_right _ (mem_product.mpr
              ⟨mem_image.mpr ⟨(u,sl.1), mem_filter.mpr ⟨fb, rfl⟩, rfl⟩, mem_univ _⟩)
          · exact absurd hr (not_le.mpr (no u sl hu us fb).1)
        · push Not at us
          obtain ⟨u', hu'⟩ := us
          exact mem_union_left _ (mem_image.mpr ⟨(u',sl), hu', rfl⟩)
      have c1 := card_le_card sub
      have c2 := card_union_le (s.M.image Prod.snd)
        (((s.F.filter fun p => p.1 = u).image Prod.snd) ×ˢ (univ : Finset (Fin d)))
      have c3 : (s.M.image Prod.snd).card ≤ s.M.card := card_image_le
      have c4 : (((s.F.filter fun p => p.1 = u).image Prod.snd) ×ˢ (univ : Finset (Fin d))).card
          ≤ rd s.F u * d := by
        rw [card_product, card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right d card_image_le
      have c5 : (univ : Finset (Fin k × Fin d)).card = k*d := by simp
      have c6 : rd s.F u < 2*h := calm.1 u hu
      have c7 : rd s.F u * d < 2*(d*h) := by nlinarith
      omega
    · push Not at c
      obtain ⟨sl, hs, hr⟩ := c
      by_contra no
      push Not at no
      have sub : (univ : Finset (Fin (k*d))) ⊆ s.M.image Prod.fst ∪
          (s.F.filter fun p => p.2 = sl.1).image Prod.fst := by
        intro u _
        by_cases um : ∀ sl', (u,sl') ∉ s.M
        · by_cases fb : (u,sl.1) ∈ s.F
          · exact mem_union_right _ (mem_image.mpr ⟨(u,sl.1), mem_filter.mpr ⟨fb, rfl⟩, rfl⟩)
          · exact absurd hr (not_le.mpr (no u sl um hs fb).2)
        · push Not at um
          obtain ⟨sl', h'⟩ := um
          exact mem_union_left _ (mem_image.mpr ⟨(u,sl'), h', rfl⟩)
      have c1 := card_le_card sub
      have c2 := card_union_le (s.M.image Prod.fst) ((s.F.filter fun p => p.2 = sl.1).image Prod.fst)
      have c3 : (s.M.image Prod.fst).card ≤ s.M.card := card_image_le
      have c4 : ((s.F.filter fun p => p.2 = sl.1).image Prod.fst).card ≤ cd s.F sl.1 := card_image_le
      have c5 : (univ : Finset (Fin (k*d))).card = k*d := by simp
      have c6 : cd s.F sl.1 < d*(2*h) := calm.2 sl hs
      have e : d*(2*h) = 2*(d*h) := by ring
      omega
  obtain ⟨u, sl, hu, hs, hf, hp⟩ := ex
  have hnot : (u,sl) ∉ s.M := hu sl
  have inv1 : Inv h (⟨insert (u,sl) s.M, s.F⟩ : St k d) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b b' h1 h2
      rcases mem_insert.mp h1 with e1 | e1 <;> rcases mem_insert.mp h2 with e2 | e2
      · simp only [Prod.mk.injEq] at e1 e2
        rw [e1.2, e2.2]
      · simp only [Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        exact absurd e2 (hu b')
      · simp only [Prod.mk.injEq] at e2
        obtain ⟨rfl, rfl⟩ := e2
        exact absurd e1 (hu b)
      · exact inv.inj1 a b b' e1 e2
    · intro a a' b h1 h2
      rcases mem_insert.mp h1 with e1 | e1 <;> rcases mem_insert.mp h2 with e2 | e2
      · simp only [Prod.mk.injEq] at e1 e2
        rw [e1.1, e2.1]
      · simp only [Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        exact absurd e2 (hs a')
      · simp only [Prod.mk.injEq] at e2
        obtain ⟨rfl, rfl⟩ := e2
        exact absurd e1 (hs a)
      · exact inv.inj2 a a' b e1 e2
    · intro a b h1
      rcases mem_insert.mp h1 with e1 | e1
      · simp only [Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        exact hf
      · exact inv.free a b e1
    · intro a b h1
      rcases mem_insert.mp h1 with e1 | e1
      · simp only [Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        exact hp
      · exact inv.paid a b e1
  have calm1 : Calm (2*h) (⟨insert (u,sl) s.M, s.F⟩ : St k d) :=
    ⟨fun a ha => calm.1 a (fun b hb => ha b (mem_insert_of_mem hb)),
     fun b hb => calm.2 b (fun a ha => hb a (mem_insert_of_mem ha))⟩
  have lt : k*d - (insert (u,sl) s.M).card < n := by
    rw [card_insert_of_notMem hnot]
    omega
  obtain ⟨s', e, sub, i', c'⟩ := ih _ lt ⟨insert (u,sl) s.M, s.F⟩ rfl inv1 calm1 bud
  exact ⟨s', e, (subset_insert _ _).trans sub, i', c'⟩

theorem main {k d h r B : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) (hr : r ≤ h)
    (hB : 2*(d*B) + d*h*(2*(d*h)) ≤ d*h*(k*d)) :
    ∀ T : MatroidIndepQueryTree (Fin k ⊕ Fin (k*d)), ds1356_bounded_exclusion_tree r T →
    ∀ s : St k d, Inv h s → Calm h s → s.F.card + 2*r*T.depth ≤ B →
    ∃ (s' : St k d) (b : Bool), Inv h s' ∧ Calm h s' ∧ s'.F.card ≤ B ∧ s.M ⊆ s'.M ∧ s.F ⊆ s'.F ∧
      ∀ g, Good s' g → ∀ o : Finset (Fin k ⊕ Fin (k*d)) → Bool,
        (∀ Q, o Q = true ↔ (univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
          ∀ i : Fin (k*d), g i = some a → Sum.inr i ∈ Q).card ≤ 1) →
        T.eval o = b := by
  classical
  intro T
  induction T with
  | leaf b =>
    intro _ s inv calm bud
    exact ⟨s, b, inv, calm, by simpa [MatroidIndepQueryTree.depth] using bud,
      Subset.refl _, Subset.refl _, fun g _ o _ => rfl⟩
  | query Q no yes ihn ihy =>
    intro res s inv calm bud
    simp only [ds1356_bounded_exclusion_tree] at res
    obtain ⟨hS, rn, ry⟩ := res
    have dep : (MatroidIndepQueryTree.query Q no yes).depth = 1 + max no.depth yes.depth := rfl
    rw [dep] at bud
    have b1 : 2*r*no.depth ≤ 2*r*max no.depth yes.depth := Nat.mul_le_mul_left _ (le_max_left _ _)
    have b2 : 2*r*yes.depth ≤ 2*r*max no.depth yes.depth := Nat.mul_le_mul_left _ (le_max_right _ _)
    have b3 : 2*r*(1 + max no.depth yes.depth) = 2*r + 2*r*max no.depth yes.depth := by ring
    let Fcol : Finset (Fin k) := univ.filter fun a => ∃ u sl, (u,sl) ∈ s.M ∧ Sum.inr u ∉ Q ∧ sl.1 = a
    let Gd : Finset (Fin k) := univ.filter fun a => Sum.inl a ∈ Q ∧ a ∉ Fcol
    by_cases hG : Gd.card ≤ 1
    · obtain ⟨s', b, i', c', fb, mS, fS, hev⟩ := ihy ry s inv calm (by omega)
      refine ⟨s', b, i', c', fb, mS, fS, ?_⟩
      intro g gg o ho
      have t : o Q = true := by
        rw [ho]
        refine (card_le_card ?_).trans hG
        intro a ha
        simp only [mem_filter, mem_univ, true_and] at ha
        simp only [Gd, Fcol, mem_filter, mem_univ, true_and]
        refine ⟨ha.1, ?_⟩
        rintro ⟨u, sl, hm, hq, rfl⟩
        exact hq (ha.2 u (gg.1 u sl (mS hm)))
      have := hev g gg o ho
      simpa [MatroidIndepQueryTree.eval, t] using this
    · have two : 1 < Gd.card := by omega
      obtain ⟨c1, h1, c2, h2, ne⟩ := one_lt_card.mp two
      let Sx : Finset (Fin (k*d)) := univ.filter fun u => Sum.inr u ∉ Q ∧ ∀ sl, (u,sl) ∉ s.M
      have SxC : Sx.card ≤ r := by
        refine (card_le_card ?_).trans hS
        intro u hu
        simp only [Sx, mem_filter, mem_univ, true_and] at hu ⊢
        exact hu.1
      have pr2 : ({c1,c2} : Finset (Fin k)).card = 2 := card_pair_eq_two_iff.mpr ne
      let F1 : Finset (Fin (k*d) × Fin k) := s.F ∪ Sx ×ˢ ({c1,c2} : Finset (Fin k))
      have pc : (Sx ×ˢ ({c1,c2} : Finset (Fin k))).card ≤ 2*r := by
        rw [card_product, pr2]
        omega
      have F1c : F1.card ≤ s.F.card + 2*r := (card_union_le _ _).trans (by omega)
      have rdm : ∀ u, rd s.F u ≤ rd F1 u := fun u =>
        card_le_card (filter_subset_filter _ subset_union_left)
      have cdm : ∀ c, cd s.F c ≤ cd F1 c := fun c =>
        card_le_card (filter_subset_filter _ subset_union_left)
      have rdu : ∀ u, rd F1 u ≤ rd s.F u + 2 := by
        intro u
        unfold rd
        rw [filter_union]
        refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        refine (card_le_card (?_ : _ ⊆ ({u} : Finset (Fin (k*d))) ×ˢ ({c1,c2} : Finset (Fin k)))).trans ?_
        · intro p hp
          simp only [mem_filter, mem_product] at hp
          exact mem_product.mpr ⟨mem_singleton.mpr hp.2, hp.1.2⟩
        · rw [card_product, card_singleton, pr2]
      have cdu : ∀ c, cd F1 c ≤ cd s.F c + r := by
        intro c
        unfold cd
        rw [filter_union]
        refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        refine (card_le_card (?_ : _ ⊆ Sx ×ˢ ({c} : Finset (Fin k)))).trans ?_
        · intro p hp
          simp only [mem_filter, mem_product] at hp
          exact mem_product.mpr ⟨hp.1.1, mem_singleton.mpr hp.2⟩
        · rw [card_product, card_singleton]
          omega
      have inv0 : Inv h (⟨s.M, F1⟩ : St k d) := by
        refine ⟨inv.inj1, inv.inj2, ?_, ?_⟩
        · intro u sl hm hf
          rcases mem_union.mp hf with q | q
          · exact inv.free u sl hm q
          · have := (mem_product.mp q).1
            simp only [Sx, mem_filter, mem_univ, true_and] at this
            exact this.2 sl hm
        · intro u sl hm
          rcases inv.paid u sl hm with q | q
          · exact Or.inl (q.trans (rdm u))
          · exact Or.inr (q.trans (cdm _))
      have dhh : h ≤ d*h := Nat.le_mul_of_pos_left h hd
      have calm0 : Calm (2*h) (⟨s.M, F1⟩ : St k d) := by
        refine ⟨fun u hu => ?_, fun sl hs => ?_⟩
        · have a1 := calm.1 u hu
          have a2 := rdu u
          show rd F1 u < 2*h
          omega
        · have a1 := calm.2 sl hs
          have a2 := cdu sl.1
          show cd F1 sl.1 < d*(2*h)
          have e : d*(2*h) = 2*(d*h) := by ring
          omega
      have bud0 : 2*(d*F1.card) + d*h*(2*(d*h)) ≤ d*h*(k*d) := by
        have a1 : F1.card ≤ B := by omega
        have a2 := Nat.mul_le_mul_left d a1
        omega
      obtain ⟨s1, eF, mS1, inv1, calm1⟩ := fix hd (by omega) _ ⟨s.M, F1⟩ rfl inv0 calm0 bud0
      have eF' : s1.F = F1 := eF
      obtain ⟨s', b, i', c', fb, mS, fS, hev⟩ := ihn rn s1 inv1 calm1 (by rw [eF']; omega)
      have mS1' : s.M ⊆ s1.M := mS1
      have fS1 : s.F ⊆ s1.F := by
        rw [eF']
        exact subset_union_left
      refine ⟨s', b, i', c', fb, mS1'.trans mS, fS1.trans fS, ?_⟩
      intro g gg o ho
      have f : ¬ o Q = true := by
        rw [ho]
        have key : ∀ c ∈ Gd, c = c1 ∨ c = c2 →
            (Sum.inl c ∈ Q ∧ ∀ i : Fin (k*d), g i = some c → Sum.inr i ∈ Q) := by
          intro c hc hcc
          simp only [Gd, Fcol, mem_filter, mem_univ, true_and] at hc
          refine ⟨hc.1, fun i gi => ?_⟩
          by_contra hi
          by_cases mi : ∀ sl, (i,sl) ∉ s.M
          · have m0 : i ∈ Sx := by
              simp only [Sx, mem_filter, mem_univ, true_and]
              exact ⟨hi, mi⟩
            have m00 : c ∈ ({c1,c2} : Finset (Fin k)) := by
              rcases hcc with rfl | rfl <;> simp
            have m1 : (i,c) ∈ F1 := mem_union_right _ (mem_product.mpr ⟨m0, m00⟩)
            have m2 : (i,c) ∈ s1.F := by
              rw [eF']
              exact m1
            exact gg.2 i c gi (fS m2)
          · push Not at mi
            obtain ⟨sl, hm⟩ := mi
            have := gg.1 i sl (mS (mS1' hm))
            rw [gi] at this
            exact hc.2 ⟨i, sl, hm, hi, (Option.some.inj this).symm⟩
        have sub : ({c1,c2} : Finset (Fin k)) ⊆ univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
            ∀ i : Fin (k*d), g i = some a → Sum.inr i ∈ Q := by
          intro c hc
          rcases mem_insert.mp hc with e | e
          · exact mem_filter.mpr ⟨mem_univ _, key c (e ▸ h1) (Or.inl e)⟩
          · rw [mem_singleton] at e
            exact mem_filter.mpr ⟨mem_univ _, key c (e ▸ h2) (Or.inr e)⟩
        have := card_le_card sub
        rw [pr2] at this
        omega
      have := hev g gg o ho
      simpa [MatroidIndepQueryTree.eval, f] using this

theorem complete {k d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (hk : 1 ≤ k) (s : St k d)
    (inv : Inv h s) (calm : Calm h s)
    (bud : 2*(d*s.F.card) + d*h*(2*(d*h)) ≤ d*h*(k*d)) :
    ∃ π : Fin (k*d) → Fin k × Fin d, Function.Injective π ∧ (∀ u sl, (u,sl) ∈ s.M → π u = sl) ∧
      (∀ u, (u,(π u).1) ∉ s.F) ∧ ∃ x, ∀ sl, (x,sl) ∉ s.M := by
  classical
  have dh : 0 < d*h := Nat.mul_pos hd hh
  have bg := big hd hh s inv bud
  let U : Finset (Fin (k*d)) := univ.filter fun u => ∀ sl, (u,sl) ∉ s.M
  let W : Finset (Fin k × Fin d) := univ.filter fun sl => ∀ u, (u,sl) ∉ s.M
  have memU : ∀ u, u ∈ U ↔ ∀ sl, (u,sl) ∉ s.M := fun u => by
    simp only [U, mem_filter, mem_univ, true_and]
  have memW : ∀ sl, sl ∈ W ↔ ∀ u, (u,sl) ∉ s.M := fun sl => by
    simp only [W, mem_filter, mem_univ, true_and]
  have hU : U.card = k*d - s.M.card := by
    have e : U = (s.M.image Prod.fst)ᶜ := by
      ext u
      rw [memU, mem_compl, mem_image]
      constructor
      · rintro hu ⟨p, hp, rfl⟩
        exact hu p.2 hp
      · intro hu sl hm
        exact hu ⟨(u,sl), hm, rfl⟩
    rw [e, card_compl, card_image_of_injOn, Fintype.card_fin]
    intro p hp q hq e
    exact Prod.ext e (inv.inj1 p.1 p.2 q.2 hp (by rw [e]; exact hq))
  have hW : W.card = k*d - s.M.card := by
    have e : W = (s.M.image Prod.snd)ᶜ := by
      ext sl
      rw [memW, mem_compl, mem_image]
      constructor
      · rintro hu ⟨p, hp, rfl⟩
        exact hu p.1 hp
      · intro hu u hm
        exact hu ⟨(u,sl), hm, rfl⟩
    rw [e, card_compl, card_image_of_injOn, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    intro p hp q hq e
    exact Prod.ext (inv.inj2 p.1 q.1 p.2 hp (by rw [e]; exact hq)) e
  have : Nonempty (Fin k × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨φ, hφ, φinj⟩ := dense_sub U W (k*d - s.M.card) (d*h) hU hW (by omega)
    (fun u sl => (u,sl.1) ∉ s.F) (by
      intro u hu
      refine ⟨W.filter fun sl => (u,sl.1) ∉ s.F, filter_subset _ _,
        fun w hw => (mem_filter.mp hw).2, ?_⟩
      have sub : W ⊆ (W.filter fun sl => (u,sl.1) ∉ s.F) ∪
          ((s.F.filter fun p => p.1 = u).image Prod.snd) ×ˢ (univ : Finset (Fin d)) := by
        intro sl hsl
        by_cases fb : (u,sl.1) ∈ s.F
        · exact mem_union_right _ (mem_product.mpr
            ⟨mem_image.mpr ⟨(u,sl.1), mem_filter.mpr ⟨fb, rfl⟩, rfl⟩, mem_univ _⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hsl, fb⟩)
      have a1 := (card_le_card sub).trans (card_union_le _ _)
      have a2 : (((s.F.filter fun p => p.1 = u).image Prod.snd) ×ˢ (univ : Finset (Fin d))).card
          ≤ rd s.F u * d := by
        rw [card_product, card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right d card_image_le
      have a3 : rd s.F u < h := calm.1 u ((memU u).mp hu)
      have a4 : rd s.F u * d ≤ d*h := by nlinarith
      omega) (by
      intro sl hsl
      refine ⟨U.filter fun u => (u,sl.1) ∉ s.F, filter_subset _ _,
        fun u hu => (mem_filter.mp hu).2, ?_⟩
      have sub : U ⊆ (U.filter fun u => (u,sl.1) ∉ s.F) ∪
          (s.F.filter fun p => p.2 = sl.1).image Prod.fst := by
        intro u hu
        by_cases fb : (u,sl.1) ∈ s.F
        · exact mem_union_right _ (mem_image.mpr ⟨(u,sl.1), mem_filter.mpr ⟨fb, rfl⟩, rfl⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hu, fb⟩)
      have a1 := (card_le_card sub).trans (card_union_le _ _)
      have a2 : ((s.F.filter fun p => p.2 = sl.1).image Prod.fst).card ≤ cd s.F sl.1 := card_image_le
      have a3 : cd s.F sl.1 < d*h := calm.2 sl ((memW sl).mp hsl)
      omega)
  have hc : ∀ u, (¬ ∀ sl, (u,sl) ∉ s.M) → ∃ sl, (u,sl) ∈ s.M := fun u hu => by
    push Not at hu
    exact hu
  let π : Fin (k*d) → Fin k × Fin d := fun u =>
    if hu : ∀ sl, (u,sl) ∉ s.M then φ u else Classical.choose (hc u hu)
  have πU : ∀ u, (∀ sl, (u,sl) ∉ s.M) → π u = φ u := fun u hu => dif_pos hu
  have πM : ∀ u sl, (u,sl) ∈ s.M → π u = sl := by
    intro u sl hm
    have hu : ¬ ∀ sl, (u,sl) ∉ s.M := fun a => a sl hm
    have e : π u = Classical.choose (hc u hu) := dif_neg hu
    rw [e]
    exact inv.inj1 u _ sl (Classical.choose_spec (hc u hu)) hm
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < U.card)
  refine ⟨π, ?_, πM, ?_, ⟨x, (memU x).mp hx⟩⟩
  · intro u u' e
    by_cases hu : ∀ sl, (u,sl) ∉ s.M <;> by_cases hu' : ∀ sl, (u',sl) ∉ s.M
    · rw [πU u hu, πU u' hu'] at e
      exact φinj (mem_coe.mpr ((memU u).mpr hu)) (mem_coe.mpr ((memU u').mpr hu')) e
    · exfalso
      obtain ⟨sl', hm'⟩ := hc u' hu'
      rw [πU u hu, πM u' sl' hm'] at e
      have a := (hφ u ((memU u).mpr hu)).1
      rw [e] at a
      exact (memW sl').mp a u' hm'
    · exfalso
      obtain ⟨sl, hm⟩ := hc u hu
      rw [πM u sl hm, πU u' hu'] at e
      have a := (hφ u' ((memU u').mpr hu')).1
      rw [← e] at a
      exact (memW sl).mp a u hm
    · obtain ⟨sl, hm⟩ := hc u hu
      obtain ⟨sl', hm'⟩ := hc u' hu'
      rw [πM u sl hm, πM u' sl' hm'] at e
      subst e
      exact inv.inj2 u u' sl hm hm'
  · intro u
    by_cases hu : ∀ sl, (u,sl) ∉ s.M
    · rw [πU u hu]
      exact (hφ u ((memU u).mpr hu)).2
    · obtain ⟨sl, hm⟩ := hc u hu
      rw [πM u sl hm]
      exact inv.free u sl hm

end In1391

theorem matroid_hidden_balanced_bounded_exclusion_adaptive_lower
    (k d r : ℕ) (hk : 16 ≤ k) (hd : 1 ≤ d)
    (hr : 1 ≤ r) (hrk : r ≤ k/8)
    (T : MatroidIndepQueryTree (Fin k ⊕ Fin (k*d)))
    (restricted : ds1356_bounded_exclusion_tree r T)
    (correct : ∀ (g : Fin (k*d) → Option (Fin k)) (o : Finset (Fin k ⊕ Fin (k*d)) → Bool),
      (∀ Q, o Q=true ↔ (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
        ∀ i : Fin (k*d), g i=some a → Sum.inr i ∈ Q).card ≤ 1) →
      ((∀ a, (Finset.univ.filter fun i => g i=some a).card=d) → T.eval o=true) ∧
      ((∃ i, g i=none) → T.eval o=false)) :
    d*k*(k/8) ≤ 16*r*T.depth := by
  by_contra hlt
  push Not at hlt
  obtain ⟨h, hdef⟩ : ∃ h, h = k/8 := ⟨_, rfl⟩
  rw [← hdef] at hlt hrk
  have h8 : 8*h ≤ k := by omega
  have hh : 2 ≤ h := by omega
  have hB : 2*(d*(2*r*T.depth)) + d*h*(2*(d*h)) ≤ d*h*(k*d) := by
    have p1 := Nat.mul_le_mul_left (4*d) hlt.le
    have p2 := Nat.mul_le_mul_left (4*(d*d*h)) h8
    nlinarith [p1, p2, Nat.zero_le (d*d*h*k)]
  obtain ⟨s', b, inv', calm', fb, -, -, hev⟩ := In1391.main (B := 2*r*T.depth) hd hh hrk hB T
    restricted ⟨∅, ∅⟩ ⟨by simp, by simp, by simp, by simp⟩
    ⟨fun u _ => by
        show (Finset.filter _ ∅).card < h
        rw [Finset.filter_empty, Finset.card_empty]
        omega,
     fun sl _ => by
        show (Finset.filter _ ∅).card < d*h
        rw [Finset.filter_empty, Finset.card_empty]
        exact Nat.mul_pos hd (by omega)⟩ (by simp)
  have bud : 2*(d*s'.F.card) + d*h*(2*(d*h)) ≤ d*h*(k*d) := by
    have a := Nat.mul_le_mul_left d fb
    omega
  obtain ⟨π, πinj, πM, πF, x, hx⟩ := In1391.complete hd (by omega) (by omega) s' inv' calm' bud
  have πbij : Function.Bijective π :=
    (Fintype.bijective_iff_injective_and_card π).2 ⟨πinj, by simp⟩
  let g1 : Fin (k*d) → Option (Fin k) := fun u => some (π u).1
  let g2 : Fin (k*d) → Option (Fin k) := Function.update g1 x none
  have G1 : In1391.Good s' g1 :=
    ⟨fun u sl hm => by simp only [g1, πM u sl hm], fun u c e => by
      simp only [g1, Option.some.injEq] at e
      subst e
      exact πF u⟩
  have G2 : In1391.Good s' g2 := by
    refine ⟨fun u sl hm => ?_, fun u c e => ?_⟩
    · have ne : u ≠ x := fun e => hx sl (e ▸ hm)
      have e2 : g2 u = g1 u := Function.update_of_ne ne _ _
      rw [e2]
      exact G1.1 u sl hm
    · by_cases ux : u = x
      · subst ux
        simp [g2] at e
      · have e2 : g2 u = g1 u := Function.update_of_ne ux _ _
        rw [e2] at e
        exact G1.2 u c e
  let o1 : Finset (Fin k ⊕ Fin (k*d)) → Bool := fun Q =>
    decide ((Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
        ∀ i : Fin (k*d), g1 i=some a → Sum.inr i ∈ Q).card ≤ 1)
  let o2 : Finset (Fin k ⊕ Fin (k*d)) → Bool := fun Q =>
    decide ((Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
        ∀ i : Fin (k*d), g2 i=some a → Sum.inr i ∈ Q).card ≤ 1)
  have ho1 : ∀ Q, o1 Q=true ↔ (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
        ∀ i : Fin (k*d), g1 i=some a → Sum.inr i ∈ Q).card ≤ 1 := fun Q => decide_eq_true_iff
  have ho2 : ∀ Q, o2 Q=true ↔ (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
        ∀ i : Fin (k*d), g2 i=some a → Sum.inr i ∈ Q).card ≤ 1 := fun Q => decide_eq_true_iff
  have bal : ∀ a, (Finset.univ.filter fun i => g1 i=some a).card=d := by
    intro a
    have e : (Finset.univ.filter fun i => g1 i=some a).map ⟨π, πinj⟩
        = ({a} : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin d)) := by
      ext sl
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_product, Finset.mem_singleton, and_true, g1,
        Option.some.injEq]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hsl
        obtain ⟨i, rfl⟩ := πbij.2 sl
        exact ⟨i, hsl, rfl⟩
    have c := congrArg Finset.card e
    rw [Finset.card_map, Finset.card_product] at c
    simpa using c
  have t1 := (correct g1 o1 ho1).1 bal
  have t2 := (correct g2 o2 ho2).2 ⟨x, by simp [g2]⟩
  have e1 := hev g1 G1 o1 ho1
  have e2 := hev g2 G2 o2 ho2
  rw [e1] at t1
  rw [e2, t1] at t2
  exact Bool.noConfusion t2
