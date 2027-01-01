import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSharedSupports
import AFTD.Kb.Tcs.UlamInsertionCardBound
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamRobustPopular

/-!
# ulam_insertion_branches

Topic: combinatorics   Node: 6bf72ca617fb

Provenance: helper lemma. IN-3898. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Theorem 1.2 and Section 6 Problem 2. Helper for ulam_cross_extension_deficit. Project to the restricted alphabet including the new symbol and apply the single-insertion bound there. The projected orders determine the ranks.

Let S be a subset of n labels and x outside S. Suppose two nonempty permutation families have prescribed orders a,b on S whose longest common subsequence there has length at most r. If every cross pair has a common subsequence of length at least r+1 on S with x added, the total number of distinct insertion ranks of x among S on the two sides, plus r, is at most the size of S plus two.
-/

namespace UFibre
open UBound Finset

end UFibre
open UFibre Finset UBound

theorem ulam_insertion_branches {n r : ℕ} {S : Pool n} {x : Fin n} (hx : x ∉ S) 
    {a b : Word n} (bad : S.card ≤ UBound.dist a b S + r)
    (F G : Fam n) (nf : F.Nonempty) (ng : G.Nonempty)
    (af : ∀ f ∈ F, Same f a S) (bg : ∀ g ∈ G, Same g b S)
    (good : ∀ f ∈ F, ∀ g ∈ G, UBound.dist f g (insert x S) + r < (insert x S).card) :
    (F.image (fun f => rk f S x)).card + (G.image (fun g => rk g S x)).card + r ≤
      S.card + 2 := by
  classical
  let m := S.card + 1
  have sz : (insert x S).card = m := card_insert_of_notMem hx
  obtain ⟨u,e,inside,trace,metric,_,onto⟩ := ULocal.project (insert x S) sz
  have full : univ.image e = insert x S := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => inside i) ?_
    rw [card_image_of_injective _ e.injective, card_univ, Fintype.card_fin, sz]
  obtain ⟨i,_,ei⟩ := mem_image.mp (show x ∈ univ.image e by rw [full]; exact mem_insert_self _ _)
  let T : Pool m := univ \ {i}
  have part : T.image e = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact (mem_insert.mp (inside j)).resolve_left (fun h =>
        (mem_sdiff.mp hj).2 (mem_singleton.mpr (e.injective (h.trans ei.symm))))
    · intro hy
      obtain ⟨j,hj,h⟩ := mem_image.mp (show y ∈ univ.image e by
        rw [full]; exact mem_insert_of_mem hy)
      refine mem_image.mpr ⟨j,mem_sdiff.mpr ⟨hj,?_⟩,h⟩
      intro ji
      have yx : y = x := h.symm.trans ((congrArg e (mem_singleton.mp ji)).trans ei)
      exact hx (yx ▸ hy)
  have lift (H : Fam n) (c : Word n) (hc : ∀ f ∈ H, Same f c S) :
      ∀ f ∈ H.image u, Same f (u c) T := by
    intro p hp
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    exact (trace f c T).mpr (by rw [part]; exact hc f hf)
  have fa := lift F a af
  have gb := lift G b bg
  let d := UBound.dist (u a) (u b) T
  have lower : S.card ≤ d + r := by
    obtain ⟨D,_,hd,hD⟩ := deletion (u a) (u b) T
    have agree : Same a b (S \ D.image e) := by
      refine ((trace a b _).mp hD).mono ?_
      intro y hy
      obtain ⟨ys,nd⟩ := mem_sdiff.mp hy
      rw [← part] at ys
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ys
      exact mem_image_of_mem e (mem_sdiff.mpr ⟨hj,fun hd' => nd (mem_image_of_mem e hd')⟩)
    exact bad.trans (Nat.add_le_add_right ((UBound.dist_le agree).trans
      (card_image_le.trans hd.le)) r)
  have near : ∀ p ∈ F.image u, ∀ q ∈ G.image u, UBound.dist p q univ + r < m := by
    intro p hp q hq
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hq
    rw [metric]
    exact lt_of_lt_of_eq (good f hf g hg) sz
  have upper : d + r ≤ S.card := by
    obtain ⟨p,hp⟩ := nf.image u
    obtain ⟨q,hq⟩ := ng.image u
    obtain ⟨D,_,hd,hD⟩ := deletion p q T
    have agree : Same (u a) (u b) (T \ D) := (((fa p hp).symm.mono sdiff_subset).trans hD).trans
      ((gb q hq).mono sdiff_subset)
    have le : d ≤ UBound.dist p q univ :=
      ((UBound.dist_le agree).trans hd.le).trans (dist_mono p q (subset_univ T))
    have h := near p hp q hq
    unfold m at h
    omega
  have co : ∀ p ∈ F.image u, ∀ q ∈ G.image u, m - d ≤ ulam_lcs m p q := by
    intro p hp q hq
    have h := near p hp q hq
    rw [dist_univ] at h
    unfold m at h ⊢
    omega
  have bound := ulam_insertion_card_bound (x := i) (a := u a) (b := u b) (d := d)
    (F.image u) (G.image u) (nf.image _) (ng.image _) fa gb rfl co
  choose v hv using onto
  have cnt (H : Fam n) : (H.image (fun f => rk f S x)).card ≤ (H.image u).card := by
    apply card_le_card_of_surjOn (fun p => rk (v p) S x)
    intro k hk
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hk
    refine ⟨u f,mem_image_of_mem u hf,?_⟩
    have h := (trace (v (u f)) f univ).mp (by rw [hv]; exact Same.refl _ _)
    rw [full] at h
    change rk (v (u f)) S x = rk f S x
    unfold rk
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro y hy
    exact h y (mem_insert_of_mem hy) x (mem_insert_self _ _)
  have le := (Nat.add_le_add (cnt F) (cnt G)).trans bound
  omega
