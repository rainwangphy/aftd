import AFTD.Prelude

/-!
# kneser_overlap_prefix_deficit_obstruction

Topic: combinatorics   Node: d0b0e2b41b69

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Experiments 94631, 94632 on last-visit classes.

On four-subsets of ten positions remove the intersecting family of sets containing zero but not nine. The star through nine has 84 remaining members and at most 70 disjointness neighbors among remaining vertices. Its deficiency exceeds the number of four-sets with at most a−2 points among the first 2a+1 for every a<4.
-/

open Finset in
theorem kneser_overlap_prefix_deficit_obstruction :
    let K := (range 10).powersetCard 4
    let H := K.filter fun T => 0 ∈ T ∧ 9 ∉ T
    let X := K.filter fun T => 9 ∈ T
    let Y := (K \ H).filter fun T => ∃ W ∈ X, Disjoint W T
    (∀ V ∈ H, ∀ W ∈ H, ¬Disjoint V W) ∧ X ⊆ K \ H ∧
    X.card = 84 ∧ Y.card ≤ 70 ∧
    ∀ a < 4, Y.card + (∑ j ∈ range (a+1-2), Nat.choose (2*a+1) j *
      Nat.choose (10-(2*a+1)) (4-j)) < X.card := by
  intro K H X Y
  let Z := (range 9).powersetCard 3
  have hit (V) (hv : V ∈ H) (W) (hw : W ∈ H) : ¬Disjoint V W :=
    fun dis => disjoint_left.mp dis (mem_filter.mp hv).2.1 (mem_filter.mp hw).2.1
  have xs : X ⊆ K \ H := by
    intro T h
    obtain ⟨t,v⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨t,fun e => (mem_filter.mp e).2.2 v⟩
  have eq : X = Z.image (insert 9) := by
    ext T
    constructor
    · intro h
      obtain ⟨t,v⟩ := mem_filter.mp h
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp t
      refine mem_image.mpr ⟨T.erase 9,mem_powersetCard.mpr ⟨?_,?_⟩,insert_erase v⟩
      · intro i hi
        obtain ⟨ne,mem⟩ := mem_erase.mp hi
        have := mem_range.mp (sub mem)
        exact mem_range.mpr (by omega)
      · rw [card_erase_of_mem v,sz]
    intro h
    obtain ⟨W,hw,rfl⟩ := mem_image.mp h
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hw
    have out : 9 ∉ W := fun m => (Nat.lt_irrefl 9) (mem_range.mp (sub m))
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset (by decide) (Subset.trans sub (range_mono (by decide))),
        by rw [card_insert_of_notMem out,sz]⟩,mem_insert_self _ _⟩
  have xc : X.card = 84 := by
    have inj : Set.InjOn (insert 9) (↑Z : Set (Finset ℕ)) := by
      intro A ha B hb e
      have del (W) (hw : W ∈ Z) : (insert 9 W).erase 9 = W :=
        erase_insert (fun m => (Nat.lt_irrefl 9) (mem_range.mp ((mem_powersetCard.mp hw).1 m)))
      exact (del A ha).symm.trans ((congrArg (fun W : Finset ℕ => W.erase 9) e).trans (del B hb))
    rw [eq,card_image_of_injOn inj]
    unfold Z
    rw [card_powersetCard,card_range]
    decide
  have yc : Y.card ≤ 70 := by
    have sub : Y ⊆ ((range 9).erase 0).powersetCard 4 := by
      intro T h
      obtain ⟨ht,W,hw,dis⟩ := mem_filter.mp h
      obtain ⟨t,no⟩ := mem_sdiff.mp ht
      have out : 9 ∉ T := disjoint_left.mp dis (mem_filter.mp hw).2
      have out' : 0 ∉ T := fun m => no (mem_filter.mpr ⟨t,m,out⟩)
      obtain ⟨st,eq⟩ := mem_powersetCard.mp t
      refine mem_powersetCard.mpr ⟨?_,eq⟩
      intro i hi
      have lo : i ≠ 0 := fun e => out' (e ▸ hi)
      have up : i ≠ 9 := fun e => out (e ▸ hi)
      have := mem_range.mp (st hi)
      exact mem_erase.mpr ⟨lo,mem_range.mpr (by omega)⟩
    apply (card_le_card sub).trans
    rw [card_powersetCard,card_erase_of_mem (by decide),card_range]
    decide
  refine ⟨hit,xs,xc,yc,?_⟩
  intro a ha
  have lt : 70 + (∑ j ∈ range (a+1-2), Nat.choose (2*a+1) j *
      Nat.choose (10-(2*a+1)) (4-j)) < 84 := by
    interval_cases a <;> decide +kernel
  omega
