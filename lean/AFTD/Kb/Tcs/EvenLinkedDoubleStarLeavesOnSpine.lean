import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar

/-!
# even_linked_double_star_leaves_on_spine

Topic: combinatorics   Node: e0304340c108

Provenance: helper lemma. https://arxiv.org/abs/2611.19632; structural lemma for OP-1853.

Given a red simple path on 2p vertices, p≥1, suppose its endpoints have exterior red leaf pools L and R with at least n and m vertices respectively, and their union has at least n+m vertices. Then the graph contains the even-linked double star on this path with arms n and m.
-/

open SimpleGraph Classical
open scoped BigOperators

private theorem ds1310_leaves_on_spine_copy_of_arrays {V : Type*} {G : SimpleGraph V} {p n m : ℕ}
    (path : Fin (2*p) → V) (left : Fin n → V) (right : Fin m → V)
    (hinj : Function.Injective (Sum.elim path (Sum.elim left right)))
    (hp : ∀ i j : Fin (2*p), i.val+1=j.val → G.Adj (path i) (path j))
    (hl : ∀ i : Fin (2*p), i.val=0 → ∀ l, G.Adj (path i) (left l))
    (hr : ∀ i : Fin (2*p), i.val+1=2*p → ∀ l, G.Adj (path i) (right l)) :
    (even_linked_double_star p n m).IsContained G := by
  let f := Sum.elim path (Sum.elim left right)
  refine ⟨⟨⟨f,?_⟩,hinj⟩⟩
  intro x y h
  rcases h.2 with h | h <;>
    rcases h with ⟨i,j,rfl,rfl,h|h⟩ | ⟨i,j,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ | ⟨i,j,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  all_goals dsimp [f]
  all_goals first
    | exact hp _ _ (by assumption)
    | exact (hp _ _ (by assumption)).symm
    | exact hl _ (by assumption) _
    | exact (hl _ (by assumption) _).symm
    | exact hr _ (by assumption) _
    | exact (hr _ (by assumption) _).symm

private theorem ds1310_leaves_on_spine_sum_inj {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ i j, f i ≠ g j) :
    Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (hf he)
  · exact (h x y he).elim
  · exact (h y x he.symm).elim
  · exact congrArg Sum.inr (hg he)

private theorem ds1310_leaves_on_spine_choose {V : Type*} [DecidableEq V] (L R : Finset V) (n m : ℕ)
    (hl : n ≤ L.card) (hr : m ≤ R.card) (hu : n+m ≤ (L ∪ R).card) :
    ∃ B ⊆ R, B.card=m ∧ n ≤ (L \ B).card := by
  by_cases h : m ≤ (R \ L).card
  · obtain ⟨B,hB,hc⟩ := Finset.exists_subset_card_eq h
    refine ⟨B,hB.trans Finset.sdiff_subset,hc,?_⟩
    have he : L \ B = L := by
      ext v; simp only [Finset.mem_sdiff]
      exact ⟨And.left,fun hv => ⟨hv,fun hb => (Finset.mem_sdiff.mp (hB hb)).2 hv⟩⟩
    rwa [he]
  · obtain ⟨B,hinc,hB,hc⟩ := Finset.exists_subsuperset_card_eq Finset.sdiff_subset (by omega : (R \ L).card ≤ m) hr
    refine ⟨B,hB,hc,?_⟩
    have he : L \ B = (L ∪ R) \ B := by
      ext v; simp only [Finset.mem_sdiff,Finset.mem_union]
      exact ⟨fun h => ⟨Or.inl h.1,h.2⟩,fun h => ⟨h.1.elim id
        (fun hr => by_contra fun hl => h.2 (hinc (Finset.mem_sdiff.mpr ⟨hr,hl⟩))),h.2⟩⟩
    rw [he,Finset.card_sdiff_of_subset (hB.trans Finset.subset_union_right),hc]
    omega

private theorem ds1310_leaves_on_spine_embed_fin {V : Type*} (S : Finset V) (k : ℕ) (h : k ≤ S.card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ S := by
  classical
  have he : Nonempty (Fin k ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := he
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

theorem even_linked_double_star_leaves_on_spine {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (p n m : ℕ) (hp : 0 < p) (P : Fin (2*p) ↪ V)
    (hpath : ∀ i j, i.val+1=j.val → G.Adj (P i) (P j))
    (L R : Finset V) (hl : n ≤ L.card) (hr : m ≤ R.card) (hu : n+m ≤ (L ∪ R).card)
    (hle : ∀ v ∈ L, v ∉ Set.range P ∧ G.Adj (P ⟨0,by omega⟩) v)
    (hre : ∀ v ∈ R, v ∉ Set.range P ∧ G.Adj (P ⟨2*p-1,by omega⟩) v) :
    (even_linked_double_star p n m).IsContained G := by
  obtain ⟨B,hB,hc,hrem⟩ := ds1310_leaves_on_spine_choose L R n m hl hr hu
  obtain ⟨g,hg⟩ := ds1310_leaves_on_spine_embed_fin (L \ B) n hrem
  obtain ⟨f,hf⟩ := ds1310_leaves_on_spine_embed_fin B m hc.ge
  apply ds1310_leaves_on_spine_copy_of_arrays P g f
  · apply ds1310_leaves_on_spine_sum_inj P.injective (ds1310_leaves_on_spine_sum_inj g.injective f.injective ?_)
    · rintro i (j|j) h
      · exact (hle _ (Finset.mem_sdiff.mp (hg j)).1).1 ⟨i,h⟩
      · exact (hre _ (hB (hf j))).1 ⟨i,h⟩
    · intro i j he; exact (Finset.mem_sdiff.mp (hg i)).2 (he ▸ hf j)
  · exact hpath
  · intro i hi j
    have he : i=⟨0,by omega⟩ := Fin.ext hi
    rw [he]; exact (hle _ (Finset.mem_sdiff.mp (hg j)).1).2
  · intro i hi j
    have he : i=⟨2*p-1,by omega⟩ := Fin.ext (by dsimp; omega)
    rw [he]; exact (hre _ (hB (hf j))).2
