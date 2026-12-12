import AFTD.Prelude
import AFTD.Kb.Tcs.TreeTwoPointHullCard
import AFTD.Kb.Tcs.TreeStarHullEqMetricHull
import AFTD.Kb.Tcs.PermTwoBlockFiberCard
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# fixed_core_unique_pair_anchor_subset_identity

Topic: graphs   Node: 0d944108ae00

Provenance: helper lemma. Anchor extraction for the one-extra orbit-rank route to arXiv:2612.02091v1, Conjecture 4.4.

For a finite tree, fix two distinct mandatory terminals whose mutual distance is attained by no other unordered pair of vertices. If rational vertex weights sum to zero and vanish at all mandatory terminals, then conditioning the one-extra record on that first pair and a later hull size equals the signed anchored terminal-subset count, times the exact permutation-completion factor. A unique diameter pair satisfies the distance hypothesis.
-/

open Finset SimpleGraph

namespace UniquePairAnchor
noncomputable def hull {v q : ℕ} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (x : Fin v) (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1)) : ℕ := by
  classical
  let token : Fin (q+1) → Fin v := Fin.lastCases x t
  exact ((univ : Finset (Fin v)).filter fun z => ∃ i k : Fin (q+1),
    i ≤ j ∧ k ≤ j ∧ G.dist (token (p i)) z + G.dist z (token (p k)) =
      G.dist (token (p i)) (token (p k))).card

noncomputable def conditional {v q : ℕ} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (hq : 2 ≤ q) (ia ib : Fin q) (x : Fin v) (j : Fin (q+1)) (u : ℕ) : ℕ := by
  classical
  let firstPair : Fin (q+1) := ⟨1, by omega⟩
  exact ((univ : Finset (Equiv.Perm (Fin (q+1)))).filter fun p =>
    hull G t x p firstPair = G.dist (t ia) (t ib) + 1 ∧ hull G t x p j = u).card

noncomputable def anchored {v q : ℕ} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (ia ib : Fin q) (x : Fin v) (k u : ℕ) : ℕ := by
  classical
  let remain : Finset (Fin q) := (univ.erase ia).erase ib
  exact ((powersetCard k remain).filter fun S =>
    ((univ : Finset (Fin v)).filter fun z =>
      G.dist (t ia) z + G.dist z (t ib) = G.dist (t ia) (t ib) ∨
      G.dist (t ia) z + G.dist z x = G.dist (t ia) x ∨
      ∃ i ∈ S, G.dist (t ia) z + G.dist z (t i) = G.dist (t ia) (t i)).card = u).card
end UniquePairAnchor

namespace UniquePairAnchorGlue
open Finset SimpleGraph Classical

variable {v q : ℕ}

abbrev tok (t : Fin q ↪ Fin v) (x : Fin v) : Fin (q+1) → Fin v := Fin.lastCases x t

lemma tok_cs (t : Fin q ↪ Fin v) (x : Fin v) (i : Fin q) : tok t x i.castSucc = t i := by simp [tok]
lemma tok_last (t : Fin q ↪ Fin v) (x : Fin v) : tok t x (Fin.last q) = x := by simp [tok]

lemma tok_inj (t : Fin q ↪ Fin v) (x : Fin v) (hx : ∀ i, t i ≠ x) : Function.Injective (tok t x) := by
  intro a b h
  rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
  · rw [tok_cs, tok_cs] at h; rw [t.injective h]
  · rw [tok_cs, tok_last] at h; exact absurd h (hx a')
  · rw [tok_cs, tok_last] at h; exact absurd h.symm (hx b')
  · rfl

lemma fin_lt_two (hq : 2 ≤ q) (i : Fin (q+1)) (h : i.val < 2) :
    i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
  rcases i with ⟨n, hn⟩
  simp only [Fin.mk.injEq]
  simp only at h
  omega

lemma hull_eq (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (x : Fin v) (p : Equiv.Perm (Fin (q+1)))
    (j : Fin (q+1)) :
    UniquePairAnchor.hull G t x p j =
      (tree_metric_hull G ((univ.filter (fun i : Fin (q+1) => i ≤ j)).image (fun i => tok t x (p i)))).card := by
  unfold UniquePairAnchor.hull
  apply congrArg Finset.card
  ext z
  rw [tree_metric_hull_mem]
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨i, k, hi, hk, h⟩
    exact ⟨_, ⟨i, hi, rfl⟩, _, ⟨k, hk, rfl⟩, h⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨k, hk, rfl⟩, h⟩
    exact ⟨i, k, hi, hk, h⟩

lemma hull_one (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v) (hq : 2 ≤ q) (x : Fin v)
    (p : Equiv.Perm (Fin (q+1))) :
    UniquePairAnchor.hull G t x p ⟨1, by omega⟩ =
      G.dist (tok t x (p ⟨0, by omega⟩)) (tok t x (p ⟨1, by omega⟩)) + 1 := by
  rw [hull_eq, ← tree_two_point_hull_card G ht]
  apply congrArg Finset.card
  apply congrArg
  ext y
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i.val ≤ 1 := hi
    rcases fin_lt_two hq i (by omega) with h | h
    · left; rw [h]
    · right; rw [h]
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by omega⟩, by simp [Fin.le_def], rfl⟩
    · exact ⟨⟨1, by omega⟩, le_refl _, rfl⟩

def pair (hq : 2 ≤ q) (ia ib : Fin q) (p : Equiv.Perm (Fin (q+1))) : Prop :=
  (p ⟨0, by omega⟩ = ia.castSucc ∧ p ⟨1, by omega⟩ = ib.castSucc) ∨
  (p ⟨0, by omega⟩ = ib.castSucc ∧ p ⟨1, by omega⟩ = ia.castSucc)

lemma hull_one_iff (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v) (hq : 2 ≤ q)
    (ia ib : Fin q)
    (hu : ∀ u w, G.dist u w = G.dist (t ia) (t ib) →
      (u = t ia ∧ w = t ib) ∨ (u = t ib ∧ w = t ia))
    (x : Fin v) (hx : ∀ i, t i ≠ x) (p : Equiv.Perm (Fin (q+1))) :
    UniquePairAnchor.hull G t x p ⟨1, by omega⟩ = G.dist (t ia) (t ib) + 1 ↔ pair hq ia ib p := by
  rw [hull_one G ht t hq]
  constructor
  · intro h
    have h' := Nat.add_right_cancel h
    rcases hu _ _ h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      exact ⟨tok_inj t x hx (h1.trans (tok_cs t x ia).symm), tok_inj t x hx (h2.trans (tok_cs t x ib).symm)⟩
    · right
      exact ⟨tok_inj t x hx (h1.trans (tok_cs t x ib).symm), tok_inj t x hx (h2.trans (tok_cs t x ia).symm)⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h1, h2, tok_cs, tok_cs]
    · rw [h1, h2, tok_cs, tok_cs, SimpleGraph.dist_comm]

lemma hull_after (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (x x' : Fin v)
    (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1)) (hm : j < p.symm (Fin.last q)) :
    UniquePairAnchor.hull G t x p j = UniquePairAnchor.hull G t x' p j := by
  rw [hull_eq, hull_eq]
  have : (univ.filter (fun i : Fin (q+1) => i ≤ j)).image (fun i => tok t x (p i))
      = (univ.filter (fun i : Fin (q+1) => i ≤ j)).image (fun i => tok t x' (p i)) := by
    apply Finset.image_congr
    intro i hi
    have hi' : i ≤ j := (mem_filter.mp hi).2
    have hne : p i ≠ Fin.last q := by
      intro h
      have h2 : p.symm (Fin.last q) = i := by rw [← h]; simp
      rw [h2] at hm
      exact absurd hi' (not_le.mpr hm)
    rcases Fin.eq_castSucc_or_eq_last (p i) with ⟨k, hk⟩ | hk
    · show tok t x (p i) = tok t x' (p i)
      rw [hk, tok_cs, tok_cs]
    · exact absurd hk hne
  rw [this]

noncomputable def Sp (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1)) : Finset (Fin q) :=
  univ.filter (fun i => ∃ k : Fin (q+1), 2 ≤ k.val ∧ k ≤ j ∧ p k = i.castSucc)

noncomputable def A2 (j : Fin (q+1)) : Finset (Fin (q+1)) := univ.filter (fun k => 2 ≤ k.val ∧ k ≤ j)

noncomputable def B2 (S : Finset (Fin q)) : Finset (Fin (q+1)) := insert (Fin.last q) (S.map Fin.castSuccEmb)

lemma A2_card (j : Fin (q+1)) (hj : 2 ≤ j.val) : (A2 j).card = j.val - 1 := by
  have h : (A2 j).map Fin.valEmbedding = Finset.Icc 2 j.val := by
    ext n
    simp only [A2, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Icc]
    constructor
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨n, by omega⟩, ⟨h1, h2⟩, rfl⟩
  have h2 := congrArg Finset.card h
  rw [card_map, Nat.card_Icc] at h2
  omega

lemma cs_mem_B2 (S : Finset (Fin q)) (i : Fin q) : i.castSucc ∈ B2 S ↔ i ∈ S := by
  simp [B2, Fin.castSucc_ne_last]

lemma last_mem_B2 (S : Finset (Fin q)) : Fin.last q ∈ B2 S := by simp [B2]

lemma B2_card (S : Finset (Fin q)) : (B2 S).card = S.card + 1 := by
  unfold B2
  rw [card_insert_of_notMem, card_map]
  simp [Fin.castSucc_ne_last]

lemma mem_Sp (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1)) (i : Fin q) :
    i ∈ Sp p j ↔ i.castSucc ∈ (A2 j).image p := by
  simp only [Sp, A2, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨k, h1, h2, h3⟩; exact ⟨k, ⟨h1, h2⟩, h3⟩
  · rintro ⟨k, ⟨h1, h2⟩, h3⟩; exact ⟨k, h1, h2, h3⟩

lemma m_ge (hq : 2 ≤ q) (ia ib : Fin q) (p : Equiv.Perm (Fin (q+1))) (hp : pair hq ia ib p) :
    2 ≤ (p.symm (Fin.last q)).val := by
  by_contra hlt
  have hm : p (p.symm (Fin.last q)) = Fin.last q := by simp
  rcases fin_lt_two hq _ (not_le.mp hlt) with h | h <;> rw [h] at hm <;> rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at hm; exact Fin.castSucc_ne_last _ hm
  · rw [h1] at hm; exact Fin.castSucc_ne_last _ hm
  · rw [h2] at hm; exact Fin.castSucc_ne_last _ hm
  · rw [h2] at hm; exact Fin.castSucc_ne_last _ hm

lemma img_eq (hq : 2 ≤ q) (ia ib : Fin q) (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1))
    (hp : pair hq ia ib p) (hm : p.symm (Fin.last q) ≤ j) :
    (A2 j).image p = B2 (Sp p j) := by
  ext y
  rcases Fin.eq_castSucc_or_eq_last y with ⟨i, rfl⟩ | rfl
  · rw [cs_mem_B2, mem_Sp]
  · constructor
    · intro _; exact last_mem_B2 _
    · intro _
      rw [mem_image]
      exact ⟨p.symm (Fin.last q), by simp only [A2, mem_filter, mem_univ, true_and]; exact ⟨m_ge hq ia ib p hp, hm⟩, by simp⟩

lemma Sp_mem (hq : 2 ≤ q) (ia ib : Fin q) (hne : ia ≠ ib) (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1))
    (hj : 2 ≤ j.val)
    (hp : pair hq ia ib p) (hm : p.symm (Fin.last q) ≤ j) :
    Sp p j ∈ powersetCard (j.val - 2) ((univ.erase ia).erase ib) := by
  rw [mem_powersetCard]
  constructor
  · intro i hi
    obtain ⟨k, h1, h2, h3⟩ := (mem_filter.mp hi).2
    have hk0 : k ≠ ⟨0, by omega⟩ := by intro h; rw [h] at h1; simp at h1
    have hk1 : k ≠ ⟨1, by omega⟩ := by intro h; rw [h] at h1; simp at h1
    have key : ∀ i' : Fin q, (p ⟨0, by omega⟩ = i'.castSucc ∨ p ⟨1, by omega⟩ = i'.castSucc) → i ≠ i' := by
      rintro i' (h | h) rfl
      · exact hk0 (p.injective (h3.trans h.symm))
      · exact hk1 (p.injective (h3.trans h.symm))
    have ha : i ≠ ia := by
      rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact key ia (Or.inl e1)
      · exact key ia (Or.inr e2)
    have hb : i ≠ ib := by
      rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact key ib (Or.inr e2)
      · exact key ib (Or.inl e1)
    simp [ha, hb]
  · have h := congrArg Finset.card (img_eq hq ia ib p j hp hm)
    rw [card_image_of_injective _ p.injective, A2_card j hj, B2_card] at h
    omega

noncomputable def Blk (hq : 2 ≤ q) (ia ib : Fin q) (j : Fin (q+1)) (S : Finset (Fin q)) :
    Finset (Equiv.Perm (Fin (q+1))) :=
  univ.filter fun p =>
    (∀ k ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (q+1))), p k ∈ ({ia.castSucc, ib.castSucc} : Finset (Fin (q+1)))) ∧
    (∀ k ∈ A2 j, p k ∈ B2 S)

lemma blk_of (hq : 2 ≤ q) (ia ib : Fin q) (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1))
    (hp : pair hq ia ib p) (hm : p.symm (Fin.last q) ≤ j) : p ∈ Blk hq ia ib j (Sp p j) := by
  simp only [Blk, mem_filter, mem_univ, true_and]
  constructor
  · intro k hk
    simp only [mem_insert, mem_singleton] at hk ⊢
    rcases hk with rfl | rfl <;> rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left; exact e1
    · right; exact e1
    · right; exact e2
    · left; exact e2
  · intro k hk
    rw [← img_eq hq ia ib p j hp hm]
    exact mem_image_of_mem _ hk

lemma of_blk (hq : 2 ≤ q) (ia ib : Fin q) (hne : ia ≠ ib) (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1))
    (hj : 2 ≤ j.val) (S : Finset (Fin q)) (hS : S.card = j.val - 2)
    (hb : p ∈ Blk hq ia ib j S) :
    pair hq ia ib p ∧ p.symm (Fin.last q) ≤ j ∧ Sp p j = S := by
  simp only [Blk, mem_filter, mem_univ, true_and] at hb
  obtain ⟨h1, h2⟩ := hb
  have e0 := h1 ⟨0, by omega⟩ (by simp)
  have e1 := h1 ⟨1, by omega⟩ (by simp)
  simp only [mem_insert, mem_singleton] at e0 e1
  have hne01 : p ⟨0, by omega⟩ ≠ p ⟨1, by omega⟩ := by
    intro h; have := p.injective h; simp at this
  have hpair : pair hq ia ib p := by
    rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1
    · exact absurd (e0.trans e1.symm) hne01
    · left; exact ⟨e0, e1⟩
    · right; exact ⟨e0, e1⟩
    · exact absurd (e0.trans e1.symm) hne01
  have himg : (A2 j).image p = B2 S := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
      exact h2 k hk
    · rw [card_image_of_injective _ p.injective, A2_card j hj, B2_card, hS]; omega
  have hm : p.symm (Fin.last q) ≤ j := by
    have hl : Fin.last q ∈ (A2 j).image p := by rw [himg]; exact last_mem_B2 S
    obtain ⟨k, hk, hk2⟩ := mem_image.mp hl
    have : p.symm (Fin.last q) = k := by rw [← hk2]; simp
    rw [this]
    exact (mem_filter.mp hk).2.2
  refine ⟨hpair, hm, ?_⟩
  ext i
  rw [mem_Sp, himg, cs_mem_B2]

lemma blk_card (hq : 2 ≤ q) (ia ib : Fin q) (hne : ia ≠ ib) (j : Fin (q+1)) (hj : 2 ≤ j.val)
    (S : Finset (Fin q)) (hS : S ∈ powersetCard (j.val - 2) ((univ.erase ia).erase ib)) :
    (Blk hq ia ib j S).card = 2 * (j.val - 1).factorial * (q - j.val).factorial := by
  rw [mem_powersetCard] at hS
  obtain ⟨hsub, hcard⟩ := hS
  have hA1 : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (q+1))).card = 2 := by
    rw [card_pair]; simp
  have hB1 : ({ia.castSucc, ib.castSucc} : Finset (Fin (q+1))).card = 2 := by
    rw [card_pair]; intro h; exact hne (Fin.castSucc_injective _ h)
  have hdA : Disjoint ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (q+1))) (A2 j) := by
    rw [Finset.disjoint_left]
    intro k hk hk2
    have h2 := (mem_filter.mp hk2).2.1
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp at h2
  have hdB : Disjoint ({ia.castSucc, ib.castSucc} : Finset (Fin (q+1))) (B2 S) := by
    rw [Finset.disjoint_left]
    intro k hk hk2
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · have := hsub ((cs_mem_B2 S ia).mp hk2); simp at this
    · have := hsub ((cs_mem_B2 S ib).mp hk2); simp at this
  have h := perm_two_block_fiber_card ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (q+1))) (A2 j)
    ({ia.castSucc, ib.castSucc} : Finset (Fin (q+1))) (B2 S) hdA hdB (hA1.trans hB1.symm)
    (by rw [A2_card j hj, B2_card, hcard]; omega)
  have hjq : j.val ≤ q := Nat.lt_succ_iff.mp j.isLt
  rw [hA1, A2_card j hj, Fintype.card_fin] at h
  have e : q + 1 - 2 - (j.val - 1) = q - j.val := by omega
  rw [e, Nat.factorial_two] at h
  unfold Blk
  convert h

lemma hull_in (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v) (hq : 2 ≤ q)
    (ia ib : Fin q) (x : Fin v) (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1)) (hj : 2 ≤ j.val)
    (hp : pair hq ia ib p) (hm : p.symm (Fin.last q) ≤ j) :
    UniquePairAnchor.hull G t x p j =
      ((univ : Finset (Fin v)).filter fun z =>
        G.dist (t ia) z + G.dist z (t ib) = G.dist (t ia) (t ib) ∨
        G.dist (t ia) z + G.dist z x = G.dist (t ia) x ∨
        ∃ i ∈ Sp p j, G.dist (t ia) z + G.dist z (t i) = G.dist (t ia) (t i)).card := by
  rw [hull_eq]
  have hT : (univ.filter (fun i : Fin (q+1) => i ≤ j)).image (fun i => tok t x (p i))
      = insert (t ia) (insert (t ib) (insert x ((Sp p j).image t))) := by
    ext y
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases h2 : 2 ≤ i.val
      · rcases Fin.eq_castSucc_or_eq_last (p i) with ⟨k, hk⟩ | hk
        · right; right; right
          exact ⟨k, mem_filter.mpr ⟨mem_univ _, i, h2, hi, hk⟩, by rw [hk, tok_cs]⟩
        · right; right; left
          rw [hk, tok_last]
      · rcases fin_lt_two hq i (not_le.mp h2) with h | h <;> rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · left; rw [h, e1, tok_cs]
        · right; left; rw [h, e1, tok_cs]
        · right; left; rw [h, e2, tok_cs]
        · left; rw [h, e2, tok_cs]
    · have h0j : (⟨0, by omega⟩ : Fin (q+1)) ≤ j := by simp [Fin.le_def]
      have h1j : (⟨1, by omega⟩ : Fin (q+1)) ≤ j := by simp [Fin.le_def]; omega
      rintro (rfl | rfl | rfl | ⟨k, hk, rfl⟩)
      · rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact ⟨_, h0j, by rw [e1, tok_cs]⟩
        · exact ⟨_, h1j, by rw [e2, tok_cs]⟩
      · rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact ⟨_, h1j, by rw [e2, tok_cs]⟩
        · exact ⟨_, h0j, by rw [e1, tok_cs]⟩
      · exact ⟨p.symm (Fin.last q), hm, by rw [Equiv.apply_symm_apply, tok_last]⟩
      · obtain ⟨i, -, hi, hk2⟩ := (mem_filter.mp hk).2
        exact ⟨i, hi, by rw [hk2, tok_cs]⟩
  rw [hT, ← tree_star_hull_eq_metric_hull G ht]
  apply congrArg Finset.card
  ext z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨b, hb, h⟩
    simp only [mem_insert, mem_image] at hb
    rcases hb with rfl | rfl | rfl | ⟨i, hi, rfl⟩
    · rw [SimpleGraph.dist_self] at h
      have hz : G.dist (t ia) z = 0 := by omega
      have := (ht.connected.dist_eq_zero_iff).mp hz
      subst this
      left; simp
    · left; exact h
    · right; left; exact h
    · right; right; exact ⟨i, hi, h⟩
  · rintro (h | h | ⟨i, hi, h⟩)
    · exact ⟨t ib, by simp, h⟩
    · exact ⟨x, by simp, h⟩
    · exact ⟨t i, by simp only [mem_insert, mem_image]; right; right; right; exact ⟨i, hi, rfl⟩, h⟩

lemma count_in (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v) (hq : 2 ≤ q)
    (ia ib : Fin q) (hne : ia ≠ ib) (x : Fin v) (j : Fin (q+1)) (hj : 2 ≤ j.val) (u : ℕ) :
    ((univ : Finset (Equiv.Perm (Fin (q+1)))).filter fun p =>
      pair hq ia ib p ∧ p.symm (Fin.last q) ≤ j ∧ UniquePairAnchor.hull G t x p j = u).card
      = (2 * (j.val - 1).factorial * (q - j.val).factorial) *
        UniquePairAnchor.anchored G t ia ib x (j.val - 2) u := by
  unfold UniquePairAnchor.anchored
  have hset : ((univ : Finset (Equiv.Perm (Fin (q+1)))).filter fun p =>
      pair hq ia ib p ∧ p.symm (Fin.last q) ≤ j ∧ UniquePairAnchor.hull G t x p j = u)
      = ((powersetCard (j.val - 2) ((univ.erase ia).erase ib)).filter fun S =>
          ((univ : Finset (Fin v)).filter fun z =>
            G.dist (t ia) z + G.dist z (t ib) = G.dist (t ia) (t ib) ∨
            G.dist (t ia) z + G.dist z x = G.dist (t ia) x ∨
            ∃ i ∈ S, G.dist (t ia) z + G.dist z (t i) = G.dist (t ia) (t i)).card = u).biUnion
        (fun S => Blk hq ia ib j S) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨hp, hm, hh⟩
      refine ⟨Sp p j, ⟨Sp_mem hq ia ib hne p j hj hp hm, ?_⟩, blk_of hq ia ib p j hp hm⟩
      rw [← hull_in G ht t hq ia ib x p j hj hp hm]; exact hh
    · rintro ⟨S, ⟨hS, hc⟩, hb⟩
      obtain ⟨hp, hm, hSp⟩ := of_blk hq ia ib hne p j hj S (mem_powersetCard.mp hS).2 hb
      refine ⟨hp, hm, ?_⟩
      rw [hull_in G ht t hq ia ib x p j hj hp hm, hSp]; exact hc
  rw [hset, card_biUnion]
  · rw [Finset.sum_congr rfl (fun S hS => blk_card hq ia ib hne j hj S (mem_filter.mp hS).1)]
    rw [sum_const, smul_eq_mul, mul_comm]
  · intro S hS S' hS' hSS
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    have h1 := (of_blk hq ia ib hne p j hj S (mem_powersetCard.mp (mem_filter.mp hS).1).2 hp).2.2
    have h2 := (of_blk hq ia ib hne p j hj S' (mem_powersetCard.mp (mem_filter.mp hS').1).2 hp').2.2
    exact hSS (h1.symm.trans h2)

lemma cond_eq (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v) (hq : 2 ≤ q)
    (ia ib : Fin q) (hne : ia ≠ ib)
    (hu : ∀ u w, G.dist u w = G.dist (t ia) (t ib) →
      (u = t ia ∧ w = t ib) ∨ (u = t ib ∧ w = t ia))
    (x : Fin v) (hx : ∀ i, t i ≠ x) (j : Fin (q+1)) (hj : 2 ≤ j.val) (u : ℕ) :
    UniquePairAnchor.conditional G t hq ia ib x j u
      = (2 * (j.val - 1).factorial * (q - j.val).factorial) *
          UniquePairAnchor.anchored G t ia ib x (j.val - 2) u
        + ((univ : Finset (Equiv.Perm (Fin (q+1)))).filter fun p =>
            pair hq ia ib p ∧ ¬ p.symm (Fin.last q) ≤ j ∧ UniquePairAnchor.hull G t (t ia) p j = u).card := by
  rw [← count_in G ht t hq ia ib hne x j hj u]
  unfold UniquePairAnchor.conditional
  dsimp only
  have h1 : ((univ : Finset (Equiv.Perm (Fin (q+1)))).filter fun p =>
      UniquePairAnchor.hull G t x p ⟨1, by omega⟩ = G.dist (t ia) (t ib) + 1 ∧
        UniquePairAnchor.hull G t x p j = u)
      = (univ : Finset (Equiv.Perm (Fin (q+1)))).filter fun p =>
        pair hq ia ib p ∧ UniquePairAnchor.hull G t x p j = u := by
    ext p
    simp only [mem_filter, mem_univ, true_and]
    rw [hull_one_iff G ht t hq ia ib hu x hx p]
  rw [h1, ← Finset.card_filter_add_card_filter_not (fun p : Equiv.Perm (Fin (q+1)) => p.symm (Fin.last q) ≤ j)]
  congr 1
  · apply congrArg Finset.card
    ext p
    simp only [mem_filter, mem_univ, true_and]
    tauto
  · apply congrArg Finset.card
    ext p
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hp, hh⟩, hm⟩
      exact ⟨hp, hm, by rw [← hull_after G t x (t ia) p j (not_le.mp hm)]; exact hh⟩
    · rintro ⟨hp, hm, hh⟩
      exact ⟨⟨hp, by rw [hull_after G t x (t ia) p j (not_le.mp hm)]; exact hh⟩, hm⟩

lemma cond_exists (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v) (hq : 2 ≤ q)
    (ia ib : Fin q) (hne : ia ≠ ib)
    (hu : ∀ u w, G.dist u w = G.dist (t ia) (t ib) →
      (u = t ia ∧ w = t ib) ∨ (u = t ib ∧ w = t ia))
    (j : Fin (q+1)) (hj : 2 ≤ j.val) (u : ℕ) :
    ∃ C : ℕ, ∀ x : Fin v, (∀ i, t i ≠ x) →
      UniquePairAnchor.conditional G t hq ia ib x j u
        = (2 * (j.val - 1).factorial * (q - j.val).factorial) *
            UniquePairAnchor.anchored G t ia ib x (j.val - 2) u + C :=
  ⟨_, fun x hx => cond_eq G ht t hq ia ib hne hu x hx j hj u⟩

end UniquePairAnchorGlue

open Finset SimpleGraph in
theorem fixed_core_unique_pair_anchor_subset_identity {v q : ℕ}
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hq : 3 ≤ q)
    (ia ib : Fin q) (hne : ia ≠ ib)
    (hu : ∀ u w, G.dist u w = G.dist (t ia) (t ib) →
      (u = t ia ∧ w = t ib) ∨ (u = t ib ∧ w = t ia))
    (a : Fin v → ℚ) (hz : (∑ x, a x) = 0) (hleaf : ∀ i, a (t i) = 0)
    (j : Fin (q+1)) (hj : 2 ≤ j.val) (u : ℕ) :
    (∑ x, a x * (UniquePairAnchor.conditional G t (by omega) ia ib x j u : ℚ)) =
      ((2 * (j.val-1).factorial * (q-j.val).factorial : ℕ) : ℚ) *
        ∑ x, a x * (UniquePairAnchor.anchored G t ia ib x (j.val-2) u : ℚ) := by
  have hq2 : 2 ≤ q := by omega
  obtain ⟨C, hC⟩ := UniquePairAnchorGlue.cond_exists G ht t hq2 ia ib hne hu j hj u
  have key : ∀ x, a x * (UniquePairAnchor.conditional G t hq2 ia ib x j u : ℚ) =
      ((2 * (j.val-1).factorial * (q-j.val).factorial : ℕ) : ℚ) *
        (a x * (UniquePairAnchor.anchored G t ia ib x (j.val-2) u : ℚ)) + (C : ℚ) * a x := by
    intro x
    by_cases hx : ∃ i, t i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [hleaf i]; simp
    · have hx' : ∀ i, t i ≠ x := fun i h => hx ⟨i, h⟩
      rw [hC x hx']
      push_cast
      ring
  rw [Finset.sum_congr rfl (fun x _ => key x), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hz]
  simp
