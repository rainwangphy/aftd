import AFTD.Prelude
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# uniform_transversal_weight_disjoint_union

Topic: combinatorics   Node: ddb07ad4295c

Provenance: helper lemma. Disjoint-component multiplicativity in arXiv:2612.00371, used to reduce the two-list deletion problem to connected families.

When every list is nonempty and every list in F is disjoint from every list in G, the normalized minimal-transversal weight of their union is the product of their weights.
-/

open Finset

private lemma uniform_transversal_weight_disjoint_union_hits_mono {V : Type*} [DecidableEq V]
    (A : Finset (Finset V)) {S T : Finset V}
    (hST : S ⊆ T) (h : ∀ B ∈ A, (S ∩ B).Nonempty) :
    ∀ B ∈ A, (T ∩ B).Nonempty := by
  intro B hB
  obtain ⟨y, hy⟩ := h B hB
  exact ⟨y, Finset.mem_inter.mpr ⟨hST (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2⟩⟩

private lemma uniform_transversal_weight_disjoint_union_subset_biUnion {V : Type*} [DecidableEq V]
    (A : Finset (Finset V)) (T : Finset V)
    (hhit : ∀ B ∈ A, (T ∩ B).Nonempty)
    (hmin : ∀ U ⊂ T, ¬ (∀ B ∈ A, (U ∩ B).Nonempty)) :
    T ⊆ A.biUnion id := by
  intro x hx
  by_contra hxnot
  apply hmin (T.erase x) (Finset.erase_ssubset hx)
  intro B hB
  obtain ⟨y, hy⟩ := hhit B hB
  rw [Finset.mem_inter] at hy
  have hyB : y ∈ B := hy.2
  have hyT : y ∈ T := hy.1
  have hyx : y ≠ x := by rintro rfl; exact hxnot (Finset.mem_biUnion.mpr ⟨B, hB, hyB⟩)
  exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hyx, hyT⟩, hyB⟩⟩

private lemma uniform_transversal_weight_disjoint_union_biUnion_union {V : Type*} [DecidableEq V]
    (F G : Finset (Finset V)) :
    (F ∪ G).biUnion id = F.biUnion id ∪ G.biUnion id := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨B, hB | hB, hxB⟩
    · exact Or.inl ⟨B, hB, hxB⟩
    · exact Or.inr ⟨B, hB, hxB⟩
  · rintro (⟨B, hB, hxB⟩ | ⟨B, hB, hxB⟩)
    · exact ⟨B, Or.inl hB, hxB⟩
    · exact ⟨B, Or.inr hB, hxB⟩

private lemma uniform_transversal_weight_disjoint_union_min_union {V : Type*} [DecidableEq V]
    (F G : Finset (Finset V))
    (hdisjoint : ∀ A ∈ F, ∀ B ∈ G, Disjoint A B)
    (TF TG : Finset V)
    (hTFhit : ∀ B ∈ F, (TF ∩ B).Nonempty)
    (hTFmin : ∀ U ⊂ TF, ¬ (∀ B ∈ F, (U ∩ B).Nonempty))
    (hTGhit : ∀ B ∈ G, (TG ∩ B).Nonempty)
    (hTGmin : ∀ U ⊂ TG, ¬ (∀ B ∈ G, (U ∩ B).Nonempty)) :
    (∀ B ∈ F ∪ G, ((TF ∪ TG) ∩ B).Nonempty) ∧
    (∀ U ⊂ TF ∪ TG, ¬ (∀ B ∈ F ∪ G, (U ∩ B).Nonempty)) := by
  have hTGsub : TG ⊆ G.biUnion id :=
    uniform_transversal_weight_disjoint_union_subset_biUnion G TG hTGhit hTGmin
  constructor
  · intro B hB
    rcases Finset.mem_union.mp hB with hB | hB
    · exact uniform_transversal_weight_disjoint_union_hits_mono F Finset.subset_union_left hTFhit B hB
    · exact uniform_transversal_weight_disjoint_union_hits_mono G Finset.subset_union_right hTGhit B hB
  · intro U hU hUhit
    obtain ⟨x, hxU', hxnotU⟩ := Finset.exists_of_ssubset hU
    rcases Finset.mem_union.mp hxU' with hxTF | hxTG
    · have h' : ∃ A ∈ F, (TF.erase x) ∩ A = ∅ := by
        have hh := hTFmin (TF.erase x) (Finset.erase_ssubset hxTF)
        push_neg at hh
        exact hh
      obtain ⟨A, hA, hAempty⟩ := h'
      have hAunion : A ∈ F ∪ G := Finset.mem_union.mpr (Or.inl hA)
      obtain ⟨y, hy⟩ := hUhit A hAunion
      rw [Finset.mem_inter] at hy
      have hyU : y ∈ U := hy.1
      have hyA : y ∈ A := hy.2
      have hyUnion : y ∈ TF ∪ TG := hU.subset hyU
      rcases Finset.mem_union.mp hyUnion with hyTF | hyTG
      · have hmem : y ∈ (TF.erase x) ∩ A :=
          Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨by rintro rfl; exact hxnotU hyU, hyTF⟩, hyA⟩
        rw [hAempty] at hmem
        simp at hmem
      · have hyUG : y ∈ G.biUnion id := hTGsub hyTG
        rw [Finset.mem_biUnion] at hyUG
        obtain ⟨B, hB, hyB⟩ := hyUG
        exact (Finset.disjoint_left.mp (hdisjoint A hA B hB)) hyA hyB
    · have h' : ∃ A ∈ G, (TG.erase x) ∩ A = ∅ := by
        have hh := hTGmin (TG.erase x) (Finset.erase_ssubset hxTG)
        push_neg at hh
        exact hh
      obtain ⟨A, hA, hAempty⟩ := h'
      have hTFsub : TF ⊆ F.biUnion id :=
        uniform_transversal_weight_disjoint_union_subset_biUnion F TF hTFhit hTFmin
      have hAunion : A ∈ F ∪ G := Finset.mem_union.mpr (Or.inr hA)
      obtain ⟨y, hy⟩ := hUhit A hAunion
      rw [Finset.mem_inter] at hy
      have hyU : y ∈ U := hy.1
      have hyA : y ∈ A := hy.2
      have hyUnion : y ∈ TF ∪ TG := hU.subset hyU
      rcases Finset.mem_union.mp hyUnion with hyTF | hyTG
      · have hyUF : y ∈ F.biUnion id := hTFsub hyTF
        rw [Finset.mem_biUnion] at hyUF
        obtain ⟨B, hB, hyB⟩ := hyUF
        exact (Finset.disjoint_left.mp (hdisjoint B hB A hA)) hyB hyA
      · have hmem : y ∈ (TG.erase x) ∩ A :=
          Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨by rintro rfl; exact hxnotU hyU, hyTG⟩, hyA⟩
        rw [hAempty] at hmem
        simp at hmem

private lemma uniform_transversal_weight_disjoint_union_decompose {V : Type*} [DecidableEq V]
    (F G : Finset (Finset V))
    (hdisjoint : ∀ A ∈ F, ∀ B ∈ G, Disjoint A B)
    (T : Finset V)
    (hThit : ∀ B ∈ F ∪ G, (T ∩ B).Nonempty)
    (hTmin : ∀ U ⊂ T, ¬ (∀ B ∈ F ∪ G, (U ∩ B).Nonempty)) :
    ((∀ B ∈ F, ((T ∩ F.biUnion id) ∩ B).Nonempty) ∧
     (∀ U ⊂ T ∩ F.biUnion id, ¬ (∀ B ∈ F, (U ∩ B).Nonempty))) ∧
    ((∀ B ∈ G, ((T ∩ G.biUnion id) ∩ B).Nonempty) ∧
     (∀ U ⊂ T ∩ G.biUnion id, ¬ (∀ B ∈ G, (U ∩ B).Nonempty))) := by
  have hTsub : T ⊆ F.biUnion id ∪ G.biUnion id := by
    have h := uniform_transversal_weight_disjoint_union_subset_biUnion (F ∪ G) T hThit hTmin
    rwa [uniform_transversal_weight_disjoint_union_biUnion_union F G] at h
  constructor
  · constructor
    · intro B hB
      obtain ⟨y, hy⟩ := hThit B (Finset.mem_union.mpr (Or.inl hB))
      rw [Finset.mem_inter] at hy
      exact ⟨y, Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨hy.1, Finset.mem_biUnion.mpr ⟨B, hB, hy.2⟩⟩, hy.2⟩⟩
    · intro U hU hUhit
      obtain ⟨x, hx', hxnotU⟩ := Finset.exists_of_ssubset hU
      rw [Finset.mem_inter] at hx'
      have hxUF : x ∈ F.biUnion id := hx'.2
      have hxUG : x ∉ G.biUnion id := by
        intro hxG
        rw [Finset.mem_biUnion] at hxUF hxG
        obtain ⟨A, hA, hxA⟩ := hxUF
        obtain ⟨B, hB, hxB⟩ := hxG
        exact (Finset.disjoint_left.mp (hdisjoint A hA B hB)) hxA hxB
      let W := U ∪ (T ∩ G.biUnion id)
      have hWT : W ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro y hy
          rcases Finset.mem_union.mp hy with hy | hy
          · exact (Finset.mem_inter.mp (hU.subset hy)).1
          · exact (Finset.mem_inter.mp hy).1
        · intro hEq
          have hxT : x ∈ T := hx'.1
          have : x ∈ W := hEq ▸ hxT
          rcases Finset.mem_union.mp this with hxU | hxU
          · exact hxnotU hxU
          · exact hxUG (Finset.mem_inter.mp hxU).2
      have hWhit : ∀ B ∈ F ∪ G, (W ∩ B).Nonempty := by
        intro B hB
        rcases Finset.mem_union.mp hB with hB | hB
        · obtain ⟨y, hy⟩ := hUhit B hB
          rw [Finset.mem_inter] at hy
          exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hy.1), hy.2⟩⟩
        · obtain ⟨y, hy⟩ := hThit B (Finset.mem_union.mpr (Or.inr hB))
          rw [Finset.mem_inter] at hy
          exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr
            (Finset.mem_inter.mpr ⟨hy.1, Finset.mem_biUnion.mpr ⟨B, hB, hy.2⟩⟩)), hy.2⟩⟩
      exact hTmin W hWT hWhit
  · constructor
    · intro B hB
      obtain ⟨y, hy⟩ := hThit B (Finset.mem_union.mpr (Or.inr hB))
      rw [Finset.mem_inter] at hy
      exact ⟨y, Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨hy.1, Finset.mem_biUnion.mpr ⟨B, hB, hy.2⟩⟩, hy.2⟩⟩
    · intro U hU hUhit
      obtain ⟨x, hx', hxnotU⟩ := Finset.exists_of_ssubset hU
      rw [Finset.mem_inter] at hx'
      have hxUG : x ∈ G.biUnion id := hx'.2
      have hxUF : x ∉ F.biUnion id := by
        intro hxF
        rw [Finset.mem_biUnion] at hxF
        obtain ⟨A, hA, hxA⟩ := hxF
        rw [Finset.mem_biUnion] at hxUG
        obtain ⟨B, hB, hxB⟩ := hxUG
        exact (Finset.disjoint_left.mp (hdisjoint A hA B hB)) hxA hxB
      let W := U ∪ (T ∩ F.biUnion id)
      have hWT : W ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro y hy
          rcases Finset.mem_union.mp hy with hy | hy
          · exact (Finset.mem_inter.mp (hU.subset hy)).1
          · exact (Finset.mem_inter.mp hy).1
        · intro hEq
          have hxT : x ∈ T := hx'.1
          have : x ∈ W := hEq ▸ hxT
          rcases Finset.mem_union.mp this with hxU | hxU
          · exact hxnotU hxU
          · exact hxUF (Finset.mem_inter.mp hxU).2
      have hWhit : ∀ B ∈ F ∪ G, (W ∩ B).Nonempty := by
        intro B hB
        rcases Finset.mem_union.mp hB with hB | hB
        · obtain ⟨y, hy⟩ := hThit B (Finset.mem_union.mpr (Or.inl hB))
          rw [Finset.mem_inter] at hy
          exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr
            (Finset.mem_inter.mpr ⟨hy.1, Finset.mem_biUnion.mpr ⟨B, hB, hy.2⟩⟩)), hy.2⟩⟩
        · obtain ⟨y, hy⟩ := hUhit B hB
          rw [Finset.mem_inter] at hy
          exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hy.1), hy.2⟩⟩
      exact hTmin W hWT hWhit

theorem uniform_transversal_weight_disjoint_union {V : Type*} [Fintype V] [DecidableEq V]
    (F G : Finset (Finset V))
    (hnonempty : ∀ E ∈ F ∪ G, E.Nonempty)
    (hdisjoint : ∀ A ∈ F, ∀ B ∈ G, Disjoint A B) (s : ℕ) :
    uniform_minimal_transversal_weight s (F ∪ G) =
      uniform_minimal_transversal_weight s F * uniform_minimal_transversal_weight s G := by
  classical
  rw [uniform_minimal_transversal_weight]
  set UF : Finset V := F.biUnion id with hUF
  set UG : Finset V := G.biUnion id with hUG
  let sF : Finset (Finset V) := Finset.univ.filter (fun T : Finset V =>
    (∀ B ∈ F, (T ∩ B).Nonempty) ∧ ∀ U ⊂ T, ¬ (∀ B ∈ F, (U ∩ B).Nonempty))
  let sG : Finset (Finset V) := Finset.univ.filter (fun T : Finset V =>
    (∀ B ∈ G, (T ∩ B).Nonempty) ∧ ∀ U ⊂ T, ¬ (∀ B ∈ G, (U ∩ B).Nonempty))
  let sFG : Finset (Finset V) := Finset.univ.filter (fun T : Finset V =>
    (∀ B ∈ F ∪ G, (T ∩ B).Nonempty) ∧ ∀ U ⊂ T, ¬ (∀ B ∈ F ∪ G, (U ∩ B).Nonempty))
  change (∑ T ∈ sFG, (1 / (s : ℝ)) ^ T.card) =
    (∑ T ∈ sF, (1 / (s : ℝ)) ^ T.card) * (∑ T ∈ sG, (1 / (s : ℝ)) ^ T.card)
  rw [Finset.sum_mul_sum]
  rw [← Finset.sum_product sF sG
    (fun p : Finset V × Finset V => (1 / (s : ℝ)) ^ p.1.card * (1 / (s : ℝ)) ^ p.2.card)]
  have hUFUG : Disjoint UF UG := by
    rw [hUF, hUG]
    rw [Finset.disjoint_left]
    intro x hxF hxG
    rw [Finset.mem_biUnion] at hxF hxG
    obtain ⟨A, hA, hxA⟩ := hxF
    obtain ⟨B, hB, hxB⟩ := hxG
    exact (Finset.disjoint_left.mp (hdisjoint A hA B hB)) hxA hxB
  refine (Finset.sum_bij'
    (fun p (_ : p ∈ sF ×ˢ sG) => p.1 ∪ p.2)
    (fun T (_ : T ∈ sFG) => (T ∩ UF, T ∩ UG))
    ?_ ?_ ?_ ?_ ?_).symm
  · intro p hp
    obtain ⟨hpF, hpG⟩ := Finset.mem_product.mp hp
    obtain ⟨h1hit, h1min⟩ := Finset.mem_filter.mp hpF |>.2
    obtain ⟨h2hit, h2min⟩ := Finset.mem_filter.mp hpG |>.2
    obtain ⟨hithit, hitmin⟩ :=
      uniform_transversal_weight_disjoint_union_min_union F G hdisjoint p.1 p.2
        h1hit h1min h2hit h2min
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hithit, hitmin⟩
  · intro T hT
    obtain ⟨hThit, hTmin⟩ := Finset.mem_filter.mp hT |>.2
    obtain ⟨⟨h1hit, h1min⟩, ⟨h2hit, h2min⟩⟩ :=
      uniform_transversal_weight_disjoint_union_decompose F G hdisjoint T hThit hTmin
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1hit, h1min⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2hit, h2min⟩⟩
  · intro p hp
    obtain ⟨hpF, hpG⟩ := Finset.mem_product.mp hp
    obtain ⟨h1hit, h1min⟩ := Finset.mem_filter.mp hpF |>.2
    obtain ⟨h2hit, h2min⟩ := Finset.mem_filter.mp hpG |>.2
    have h1sub : p.1 ⊆ UF := by
      rw [hUF]
      exact uniform_transversal_weight_disjoint_union_subset_biUnion F p.1 h1hit h1min
    have h2sub : p.2 ⊆ UG := by
      rw [hUG]
      exact uniform_transversal_weight_disjoint_union_subset_biUnion G p.2 h2hit h2min
    have hEq1 : (p.1 ∪ p.2) ∩ UF = p.1 := by
      refine Finset.Subset.antisymm ?_ ?_
      · intro x hx
        obtain ⟨hxU, hxUF⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_union.mp hxU with hx1 | hx2
        · exact hx1
        · exact absurd (h2sub hx2) ((Finset.disjoint_left.mp hUFUG) hxUF)
      · intro x hx1
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hx1), h1sub hx1⟩
    have hEq2 : (p.1 ∪ p.2) ∩ UG = p.2 := by
      refine Finset.Subset.antisymm ?_ ?_
      · intro x hx
        obtain ⟨hxU, hxUG⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_union.mp hxU with hx1 | hx2
        · exact absurd hxUG ((Finset.disjoint_left.mp hUFUG) (h1sub hx1))
        · exact hx2
      · intro x hx2
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hx2), h2sub hx2⟩
    exact Prod.ext hEq1 hEq2
  · intro T hT
    obtain ⟨hThit, hTmin⟩ := Finset.mem_filter.mp hT |>.2
    have hTsub : T ⊆ UF ∪ UG := by
      have h := uniform_transversal_weight_disjoint_union_subset_biUnion (F ∪ G) T hThit hTmin
      rwa [uniform_transversal_weight_disjoint_union_biUnion_union F G, ← hUF, ← hUG] at h
    refine Finset.Subset.antisymm ?_ ?_
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_inter.mp hx).1
      · exact (Finset.mem_inter.mp hx).1
    · intro x hxT
      rcases Finset.mem_union.mp (hTsub hxT) with hx | hx
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hxT, hx⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hxT, hx⟩))
  · intro p hp
    obtain ⟨hpF, hpG⟩ := Finset.mem_product.mp hp
    obtain ⟨h1hit, h1min⟩ := Finset.mem_filter.mp hpF |>.2
    obtain ⟨h2hit, h2min⟩ := Finset.mem_filter.mp hpG |>.2
    have h1sub : p.1 ⊆ UF := by
      rw [hUF]
      exact uniform_transversal_weight_disjoint_union_subset_biUnion F p.1 h1hit h1min
    have h2sub : p.2 ⊆ UG := by
      rw [hUG]
      exact uniform_transversal_weight_disjoint_union_subset_biUnion G p.2 h2hit h2min
    have hdisj : Disjoint p.1 p.2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.disjoint_left.mp hUFUG) (h1sub hx1) (h2sub hx2)
    have hcard : (p.1 ∪ p.2).card = p.1.card + p.2.card :=
      Finset.card_union_of_disjoint hdisj
    rw [hcard, pow_add]
