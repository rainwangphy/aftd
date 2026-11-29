import AFTD.Prelude

/-!
# even_linked_double_star_ordered_alternating_cycle

Topic: combinatorics   Node: 0a36ae4c8adf

Provenance: helper lemma. https://arxiv.org/abs/2611.19632; structural lemma for OP-1853.

Let S be a k-set, k≥2, disjoint from a finite set D of at least k+2m−1 vertices, m≥1. Each member of S misses at most m−1 neighbors in D. If a subset B of S has size at most half of k, there is a spanning alternating cycle through S and k different members of D. No two vertices of B are consecutive in the cyclic order on S, and every vertex of S retains at least m unused neighbors in D.
-/

open SimpleGraph Classical
open scoped BigOperators

private theorem ds1310_ordered_alternating_cycle_greedy {V : Type*} [DecidableEq V] {k : ℕ}
    (pool : Fin k → Finset V) (h : ∀ i, i.val < (pool i).card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ pool i := by
  induction k with
  | zero => exact ⟨Function.Embedding.ofIsEmpty, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨f,hf⟩ := ih (fun i => pool i.castSucc) (fun i => h i.castSucc)
    have hcard : (Finset.univ.map f).card < (pool (Fin.last k)).card := by
      simpa using h (Fin.last k)
    obtain ⟨z,hz,hnew⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hnot : z ∉ Set.range f := by
      rintro ⟨i,rfl⟩; exact hnew (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    refine ⟨⟨Fin.snoc f z,Fin.snoc_injective_of_injective f.injective hnot⟩,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hz
    · simpa using hf j

private theorem ds1310_ordered_alternating_cycle_separate_bad {V : Type*} (S B : Finset V) (k : ℕ) (hS : S.card=k)
    (hB : B ⊆ S) (hsmall : 2*B.card ≤ k) :
    ∃ X : Fin k ↪ V, Finset.univ.map X=S ∧ ∀ i, X i ∉ B ∨ X (finRotate k i) ∉ B := by
  classical
  let e := (Finset.equivFinOfCardEq hS).symm
  let idx (b : ↥B) := e.symm ⟨b.val,hB b.property⟩
  let pos (b : ↥B) : Fin k := ⟨2*(B.equivFin b).val,by have := (B.equivFin b).isLt; omega⟩
  have hinj : Function.Injective idx := by
    intro a b h
    have he := e.symm.injective h
    exact Subtype.ext (congrArg (fun z : ↥S => z.val) he)
  have hpos : Function.Injective pos := by
    intro a b h
    have hh := congrArg Fin.val h
    apply B.equivFin.injective; apply Fin.ext
    dsimp [pos] at hh; omega
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair pos idx hpos hinj
  let X : Fin k ↪ V := (σ.trans e).toEmbedding.trans (Function.Embedding.subtype _)
  have hx (i) : X i ∈ S := (e (σ i)).property
  have xpos (i) (hi : X i ∈ B) : i=pos ⟨X i,hi⟩ := by
    apply σ.injective
    rw [hσ]
    apply e.injective
    exact Subtype.ext (by simp [X,idx])
  refine ⟨X,?_,?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro v hv; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv; exact hx i
    · simp [hS]
  · intro i
    by_contra! hh
    have h1 := congrArg Fin.val (xpos i hh.1)
    have h2 := congrArg Fin.val (xpos (finRotate k i) hh.2)
    dsimp only [pos] at h1 h2
    have h3 := (B.equivFin ⟨X i,hh.1⟩).isLt
    have hir : (finRotate k i).val=i.val+1 := by
      cases k with
      | zero => exact i.elim0
      | succ k =>
        obtain ⟨a,ha⟩ := i
        exact congrArg Fin.val (finRotate_of_lt (by dsimp at *; omega : a < k))
    omega

theorem even_linked_double_star_ordered_alternating_cycle {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S B D : Finset V) (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hS : S.card=k) (hdis : Disjoint S D) (hB : B ⊆ S) (hbad : 2*B.card ≤ k)
    (hD : k+2*m-1 ≤ D.card)
    (hmissing : ∀ x ∈ S, (D.filter (fun v => ¬G.Adj x v)).card ≤ m-1) :
    ∃ X Y : Fin k ↪ V, Finset.univ.map X=S ∧ Finset.univ.map Y ⊆ D ∧
      (∀ i, G.Adj (X i) (Y i) ∧ G.Adj (X (finRotate k i)) (Y i)) ∧
      (∀ i, X i ∉ B ∨ X (finRotate k i) ∉ B) ∧
      ∀ i, m ≤ ((D \ Finset.univ.map Y).filter (G.Adj (X i))).card := by
  classical
  obtain ⟨X,hX,hgood⟩ := ds1310_ordered_alternating_cycle_separate_bad S B k hS hB hbad
  have hx (i) : X i ∈ S := hX ▸ Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let A (i) := D.filter (G.Adj (X i))
  have hdeg (i) : D.card ≤ (A i).card+(m-1) := by
    have h := Finset.card_filter_add_card_filter_not (s := D) (p := G.Adj (X i))
    have hh := hmissing _ (hx i); dsimp [A]; omega
  let Q (i) := A i ∩ A (finRotate k i)
  have hQ (i : Fin k) : k ≤ (Q i).card := by
    have hU : (A i ∪ A (finRotate k i)).card ≤ D.card := Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have he := Finset.card_inter_add_card_union (A i) (A (finRotate k i))
    have h1 := hdeg i; have h2 := hdeg (finRotate k i); dsimp [Q]; omega
  obtain ⟨Y,hY⟩ := ds1310_ordered_alternating_cycle_greedy Q (fun i => lt_of_lt_of_le i.isLt (hQ i))
  refine ⟨X,Y,hX,?_,?_,hgood,?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hY i)).1).1
  · intro i
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp (hY i)
    exact ⟨(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2⟩
  · intro i
    have he : (D \ Finset.univ.map Y).filter (G.Adj (X i)) = A i \ Finset.univ.map Y := by
      ext v; simp only [A,Finset.mem_filter,Finset.mem_sdiff]; tauto
    rw [he]
    have h1 := Finset.le_card_sdiff (Finset.univ.map Y) (A i)
    have h2 := hdeg i
    simp only [Finset.card_map, Finset.card_univ,Fintype.card_fin] at h1; omega
