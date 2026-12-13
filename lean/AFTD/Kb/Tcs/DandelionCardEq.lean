import AFTD.Prelude
import AFTD.Kb.Tcs.IsBalancedThickStemmedDandelion

/-!
# dandelion_card_eq

Topic: graphs   Node: 89c1fc0cff98

Provenance: helper lemma. arXiv:2612.17055 Section 1

For any finite simple graph G on vertex type V and any natural number k, if G is a balanced thick-stemmed dandelion with parameter k, then the number of vertices of G equals 2 * k + 2.
-/

/-- A balanced thick-stemmed dandelion with parameter k has 2k + 2 vertices. -/
theorem dandelion_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hG : is_balanced_thick_stemmed_dandelion G k) :
    Fintype.card V = 2 * k + 2 := by
  obtain ⟨hk, V1, V3, a, b, hV1, hV3, ha1, ha3, hb1, hb3, hab, hdisj, huniv, rest⟩ := hG
  rw [← Finset.card_univ, huniv]
  have h1 : (V1 ∪ {a} : Finset V).card = k + 1 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr ha1),
      hV1, Finset.card_singleton]
  have h2 : ((V1 ∪ {a}) ∪ V3 : Finset V).card = (k + 1) + k := by
    rw [Finset.card_union_of_disjoint, h1, hV3]
    rw [Finset.disjoint_union_left]
    exact ⟨hdisj, Finset.disjoint_singleton_left.mpr ha3⟩
  have hb : b ∉ ((V1 ∪ {a}) ∪ V3 : Finset V) := by
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨⟨hb1, fun h => hab h.symm⟩, hb3⟩
  have h3 : (((V1 ∪ {a}) ∪ V3) ∪ {b} : Finset V).card = ((k + 1) + k) + 1 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hb),
      h2, Finset.card_singleton]
  rw [h3]
  omega
