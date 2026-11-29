import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarLeavesOnSpine

/-!
# even_linked_double_star_broom_tip_obstruction

Topic: combinatorics   Node: bb8cb22359e4

Provenance: helper lemma. https://arxiv.org/abs/2611.19632; structural lemma for OP-1853.

Given a copy of a linked double star with arms n+m−1 and one, with p≥1 and m≥1, suppose the host contains no copy with arms n,m. On the supplied 2p-spine its last endpoint has fewer than m neighbors outside the spine. At least n+1 vertices off the spine are neighbors of the first endpoint and nonneighbors of the last endpoint.
-/

open SimpleGraph Classical
open scoped BigOperators

private theorem ds1310_broom_tip_obstruction_src_path {p n m : ℕ} (i j : Fin (2*p)) (hij : i.val+1=j.val) :
    (even_linked_double_star p n m).Adj (.inl i) (.inl j) := by
  refine ⟨?_,Or.inl (Or.inl ⟨i,j,rfl,rfl,Or.inl hij⟩)⟩
  intro h; have := congrArg Fin.val (Sum.inl.inj h); omega

private theorem ds1310_broom_tip_obstruction_src_left {p n m : ℕ} (i : Fin (2*p)) (l : Fin n) (hi : i.val=0) :
    (even_linked_double_star p n m).Adj (.inl i) (.inr (.inl l)) :=
  ⟨by simp,Or.inl (Or.inr (.inl ⟨i,l,hi,.inl ⟨rfl,rfl⟩⟩))⟩

private theorem ds1310_broom_tip_obstruction_src_right {p n m : ℕ} (i : Fin (2*p)) (l : Fin m) (hi : i.val+1=2*p) :
    (even_linked_double_star p n m).Adj (.inl i) (.inr (.inr l)) :=
  ⟨by simp,Or.inl (Or.inr (.inr ⟨i,l,hi,.inl ⟨rfl,rfl⟩⟩))⟩

theorem even_linked_double_star_broom_tip_obstruction {V : Type*} [Fintype V]
    (G : SimpleGraph V) (p n m : ℕ) (hp : 0 < p) (hm : 1 ≤ m)
    (f : (even_linked_double_star p (n+m-1) 1).Copy G)
    (havoid : ¬(even_linked_double_star p n m).IsContained G) :
    let P : Fin (2*p) ↪ V := ⟨fun i => f (.inl i),fun _ _ h => Sum.inl.inj (f.injective h)⟩
    let x := P ⟨0,by omega⟩
    let y := P ⟨2*p-1,by omega⟩
    (∃ B : Finset V, B.card < m ∧ ∀ v, v ∉ Set.range P → G.Adj y v → v ∈ B) ∧
      ∃ A : Finset V, n+1 ≤ A.card ∧ ∀ v ∈ A, v ∉ Set.range P ∧ G.Adj x v ∧ Gᶜ.Adj y v := by
  classical
  dsimp only
  let P : Fin (2*p) ↪ V := ⟨fun i => f (.inl i),fun _ _ h => Sum.inl.inj (f.injective h)⟩
  let x := P ⟨0,by omega⟩
  let y := P ⟨2*p-1,by omega⟩
  let left : Fin (n+m-1) ↪ V := ⟨fun i => f (.inr (.inl i)),fun _ _ h => Sum.inl.inj (Sum.inr.inj (f.injective h))⟩
  let L := Finset.univ.map left
  let E := (Finset.univ.map P)ᶜ
  let R := E.filter (G.Adj y)
  let t := f (.inr (.inr 0))
  have hL : L.card = n+m-1 := by simp [L]
  have hle (v) (hv : v ∈ L) : v ∉ Set.range P ∧ G.Adj x v := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    refine ⟨?_,f.toHom.map_rel' (ds1310_broom_tip_obstruction_src_left _ i rfl)⟩
    rintro ⟨j,h⟩; cases f.injective h
  have hre (v) (hv : v ∈ R) : v ∉ Set.range P ∧ G.Adj y v := by
    obtain ⟨he,ha⟩ := Finset.mem_filter.mp hv
    refine ⟨?_,ha⟩
    rintro ⟨i,rfl⟩; exact (Finset.mem_compl.mp he) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hmem (v) (hv : v ∉ Set.range P) (ha : G.Adj y v) : v ∈ R := by
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_compl.mpr ?_,ha⟩
    intro h; obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h; exact hv ⟨i,hi⟩
  have htn : t ∉ Set.range P := by rintro ⟨i,h⟩; cases f.injective h
  have htR : t ∈ R := hmem t htn (f.toHom.map_rel' (ds1310_broom_tip_obstruction_src_right _ 0 (by dsimp; omega)))
  have htL : t ∉ L := by
    intro ht; obtain ⟨i,_,he⟩ := Finset.mem_map.mp ht; cases Sum.inr.inj (f.injective he)
  have hlt : R.card < m := by
    by_contra! h
    apply havoid
    apply even_linked_double_star_leaves_on_spine G p n m hp P
      (fun i j hij => f.toHom.map_rel' (ds1310_broom_tip_obstruction_src_path i j hij)) L R (by omega) h _ hle hre
    have hh : insert t L ⊆ L ∪ R := Finset.insert_subset (Finset.mem_union_right _ htR) Finset.subset_union_left
    have hc := Finset.card_le_card hh; rw [Finset.card_insert_of_notMem htL,hL] at hc; omega
  refine ⟨⟨R,hlt,hmem⟩, L \ R, ?_, ?_⟩
  · have hs : insert t (L ∩ R) ⊆ R := Finset.insert_subset htR Finset.inter_subset_right
    have hn : t ∉ L ∩ R := fun h => htL (Finset.mem_inter.mp h).1
    have hh := Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem hn] at hh
    have he := Finset.card_sdiff_add_card_inter L R
    omega
  · intro v hv
    obtain ⟨hl,hr⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨he,hadj⟩ := hle v hl
    refine ⟨he,hadj,?_,fun h => hr (hmem v he h)⟩
    exact fun h => he ⟨_,h⟩
