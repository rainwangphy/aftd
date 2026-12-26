import AFTD.Prelude
import AFTD.Kb.Tcs.Op1058Split
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.Order

/-!
# op1058_split_fresh

Topic: graphs   Node: 6bf0a352a6ac

Provenance: helper lemma. Proof of the counterexample to OP-1058, arXiv:2611.03956 Question 1.1.

Let U be a finite graph on at most 12 vertices, assume all distances in the split graph are at most two, and take any independent set in power d+2 of the product of U, the complete graph on 65536 vertices, and the split graph. Some split vertex has distance at least two to all the selected split coordinates.
-/

theorem op1058_split_fresh
    {V : Type*} [Fintype V] (U : SimpleGraph V) (hc : Fintype.card V ≤ 12)
    (hdiam : ∀ a b, op1058_split.edist a b ≤ 2)
    (d : ℕ)
    (s : Finset ((V × Fin 65536) × ((Fin 128 × Fin 128) ⊕ (Fin 128 × Fin 16384))))
    (hs : (simple_graph_power ((U □ (⊤ : SimpleGraph (Fin 65536))) □ op1058_split)
      (d+2)).IsIndepSet (s : Set _)) :
    ∃ z, ∀ p ∈ s, 2 ≤ op1058_split.edist z p.2 := by
  classical
  let T := (Fin 128 × Fin 128) ⊕ (Fin 128 × Fin 16384)
  let A := (V × Fin 65536) × T
  have far (p : A) (hp : p ∈ s) (q : A) (hq : q ∈ s) (hn : p ≠ q) :
      ¬ U.edist p.1.1 q.1.1 + (⊤ : SimpleGraph (Fin 65536)).edist p.1.2 q.1.2 +
        op1058_split.edist p.2 q.2 ≤ 2 := by
    intro h
    apply hs hp hq hn
    refine ⟨hn, ?_⟩
    rw [SimpleGraph.edist_boxProd, SimpleGraph.edist_boxProd]
    exact h.trans (by simp)
  have hinj : Set.InjOn Prod.fst (s : Set A) := by
    intro p hp q hq he
    by_contra hn
    apply far p hp q hq hn
    rw [he, SimpleGraph.edist_self, SimpleGraph.edist_self, zero_add, zero_add]
    exact hdiam _ _
  have hcard : s.card ≤ 12 * 65536 := by
    rw [← Finset.card_image_of_injOn hinj]
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hc
  let c := s.filter (fun p => ∃ x, p.2 = Sum.inl x)
  have cinj : Set.InjOn (fun p : A => p.1.1) (c : Set A) := by
    intro p hp q hq he
    obtain ⟨hp, a, ha⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, b, hb⟩ := Finset.mem_filter.mp hq
    by_contra hn
    apply far p hp q hq hn
    change p.1.1 = q.1.1 at he
    rw [he, SimpleGraph.edist_self, zero_add, ha, hb]
    have h1 : (⊤ : SimpleGraph (Fin 65536)).edist p.1.2 q.1.2 ≤ 1 := by
      rw [SimpleGraph.edist_top]; split <;> simp
    have h2 : op1058_split.edist (.inl a) (.inl b) ≤ 1 :=
      SimpleGraph.edist_le_one_iff_adj_or_eq.mpr ((ne_or_eq a b).imp id (congrArg Sum.inl))
    exact (add_le_add h1 h2).trans (by norm_num)
  have ccard : c.card ≤ 12 := by
    rw [← Finset.card_image_of_injOn cinj]
    exact (Finset.card_le_univ _).trans hc
  let tag : A → Fin 128 × Fin 128 := fun p => Sum.elim id (fun _ => (0,0)) p.2
  let bad : Finset (Fin 128) := c.image (fun p => (tag p).1) ∪ c.image (fun p => (tag p).2)
  have badcard : bad.card ≤ 24 := (Finset.card_union_le _ _).trans
    (add_le_add (Finset.card_image_le.trans ccard) (Finset.card_image_le.trans ccard))
  let leaves := ((Finset.univ : Finset (Fin 128)) \ bad) ×ˢ (Finset.univ : Finset (Fin 16384))
  have plenty : s.card < leaves.card := by
    unfold leaves
    rw [Finset.card_product,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  have outside : ¬ leaves.image (Sum.inr : Fin 128 × Fin 16384 → T) ⊆ s.image Prod.snd := by
    intro h
    have hl := (Finset.card_le_card h).trans Finset.card_image_le
    rw [Finset.card_image_of_injective _ Sum.inr_injective] at hl
    exact (not_le.mpr plenty) hl
  obtain ⟨l,hl,hout⟩ := Finset.not_subset.mp outside
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hl
  have hy' : y.1 ∉ bad := (Finset.mem_sdiff.mp (Finset.mem_product.mp hy).1).2
  refine ⟨Sum.inr y, ?_⟩
  intro p hp
  suffices h : ¬ op1058_split.edist (.inr y) p.2 ≤ 1 by
    exact Order.add_one_le_of_lt (not_le.mp h)
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
  rintro (h | h)
  · cases he : p.2 with
    | inr z => rw [he] at h; exact h
    | inl x =>
      have hpc : p ∈ c := Finset.mem_filter.mpr ⟨hp, x, he⟩
      have htag : tag p = x := by simp [tag, he]
      rw [he] at h
      apply hy'
      rcases h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,hpc, by rw [htag]; exact h.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,hpc, by rw [htag]; exact h.symm⟩)
  · exact hout (Finset.mem_image.mpr ⟨p, hp, h.symm⟩)
