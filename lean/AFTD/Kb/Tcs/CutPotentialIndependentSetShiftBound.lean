import AFTD.Prelude
import AFTD.Kb.Tcs.CutPotential
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cut_potential_independent_set_shift_bound

Topic: graphs   Node: 2e0e632dbd33

Provenance: helper lemma. scout/2612-15724-a-shortcut-to-the-hajnal-szemer-edi-theorem.md:125

Let k, m, d be natural numbers with 2 ≤ k and 2 ≤ m, and let G be a finite simple graph on a finite vertex type V with card V = k * m and maxDegree at most k - 1. Let V₁, V₂ : Finset V be a partition of V into disjoint nonempty subsets whose union is Finset.univ, maximizing cut_potential G (m : ℤ) over all partitions of V into disjoint nonempty subsets whose union is Finset.univ. If U ⊂ V₁ is a nonempty independent set in G whose vertices all have at least d neighbors in V₁ (that is, d ≤ (G.neighborFinset v ∩ V₁).card for all v ∈ U), then (U.card : ℤ) ≤ 2 * ((V₁.card : ℤ) - (m : ℤ) * d) - m.
-/

private lemma cut_potential_independent_set_shift_bound_card_interedges_eq_sum
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (G.interedges A B).card = ∑ x ∈ A, (G.neighborFinset x ∩ B).card := by
  classical
  rw [SimpleGraph.interedges_def]
  rw [show (∑ x ∈ A, (G.neighborFinset x ∩ B).card) = ∑ x ∈ A, ∑ y ∈ B, (if G.Adj x y then (1:ℕ) else 0) by
    apply Finset.sum_congr rfl
    intro x hx
    have hset : G.neighborFinset x ∩ B = B.filter (fun y => G.Adj x y) := by
      ext y; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]; tauto
    rw [hset, Finset.card_filter]]
  rw [Finset.card_filter, Finset.sum_product]

private lemma cut_potential_independent_set_shift_bound_card_interedges_eq_sum_int
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ((G.interedges A B).card : ℤ) = ∑ x ∈ A, ((G.neighborFinset x ∩ B).card : ℤ) := by
  rw [cut_potential_independent_set_shift_bound_card_interedges_eq_sum G A B]
  push_cast
  rfl

private lemma cut_potential_independent_set_shift_bound_degree_split
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hcover : V₁ ∪ V₂ = Finset.univ) (x : V) :
    (G.neighborFinset x ∩ V₁).card + (G.neighborFinset x ∩ V₂).card = G.degree x := by
  classical
  have hunion : G.neighborFinset x ∩ V₁ ∪ G.neighborFinset x ∩ V₂ = G.neighborFinset x := by
    rw [← Finset.inter_union_distrib_left, hcover, Finset.inter_univ]
  have hd : Disjoint (G.neighborFinset x ∩ V₁) (G.neighborFinset x ∩ V₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  calc (G.neighborFinset x ∩ V₁).card + (G.neighborFinset x ∩ V₂).card
      = (G.neighborFinset x ∩ V₁ ∪ G.neighborFinset x ∩ V₂).card := (Finset.card_union_of_disjoint hd).symm
    _ = (G.neighborFinset x).card := by rw [hunion]
    _ = G.degree x := by rw [SimpleGraph.card_neighborFinset_eq_degree]

private lemma cut_potential_independent_set_shift_bound_neighbor_inter_indep
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V}
    (hindep : G.IsIndepSet (U : Set V)) {x : V} (hx : x ∈ U) :
    G.neighborFinset x ∩ U = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
  have hne : x ≠ y := fun h => G.irrefl (h ▸ hy.1)
  exact hindep hx hy.2 hne hy.1

/-- Bound on the size of an independent set shifted across a cut-potential maximizing partition. -/
theorem cut_potential_independent_set_shift_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k m d : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hcard : Fintype.card V = k * m)
    (hdeg : G.maxDegree ≤ k - 1)
    (V₁ V₂ : Finset V)
    (hdisj : Disjoint V₁ V₂) (hcover : V₁ ∪ V₂ = Finset.univ)
    (hne₁ : V₁.Nonempty) (hne₂ : V₂.Nonempty)
    (hmax : ∀ W₁ W₂ : Finset V, Disjoint W₁ W₂ → W₁ ∪ W₂ = Finset.univ → W₁.Nonempty → W₂.Nonempty →
      cut_potential G (m : ℤ) W₁ W₂ ≤ cut_potential G (m : ℤ) V₁ V₂)
    (U : Finset V) (hU : U ⊂ V₁) (hneU : U.Nonempty)
    (hindep : G.IsIndepSet (U : Set V))
    (hdegU : ∀ v ∈ U, d ≤ (G.neighborFinset v ∩ V₁).card) :
    (U.card : ℤ) ≤ 2 * ((V₁.card : ℤ) - (m : ℤ) * d) - m := by
  classical
  have hUV₁ : U ⊆ V₁ := hU.subset
  set W₁ : Finset V := V₁ \ U with hW₁def
  set W₂ : Finset V := V₂ ∪ U with hW₂def
  have hdisj_sdiff : Disjoint W₁ U := Finset.sdiff_disjoint
  have hW₁union : W₁ ∪ U = V₁ := Finset.sdiff_union_of_subset hUV₁
  have hdisjV₂U : Disjoint V₂ U := hdisj.symm.mono (le_refl V₂) hUV₁
  have hdisjW₁W₂ : Disjoint W₁ W₂ := by
    rw [hW₂def, Finset.disjoint_union_right]
    exact ⟨hdisj.mono Finset.sdiff_subset (le_refl V₂), hdisj_sdiff⟩
  have hcoverW : W₁ ∪ W₂ = Finset.univ := by
    have e1 : W₁ ∪ W₂ = (W₁ ∪ U) ∪ V₂ := by
      rw [hW₂def]; ext x; simp only [Finset.mem_union]; tauto
    rw [e1, hW₁union, hcover]
  have hneW₁ : W₁.Nonempty := by
    obtain ⟨x, hxV₁, hxU⟩ := Finset.exists_of_ssubset hU
    exact ⟨x, by rw [hW₁def, Finset.mem_sdiff]; exact ⟨hxV₁, hxU⟩⟩
  have hneW₂ : W₂.Nonempty := hne₂.mono (by rw [hW₂def]; exact Finset.subset_union_left)
  have hptW₂ : ∀ x, ((G.neighborFinset x ∩ W₂).card : ℤ)
      = ((G.neighborFinset x ∩ V₂).card : ℤ) + ((G.neighborFinset x ∩ U).card : ℤ) := by
    intro x
    have hun : G.neighborFinset x ∩ W₂ = (G.neighborFinset x ∩ V₂) ∪ (G.neighborFinset x ∩ U) := by
      rw [hW₂def, Finset.inter_union_distrib_left]
    have hd : Disjoint (G.neighborFinset x ∩ V₂) (G.neighborFinset x ∩ U) :=
      hdisjV₂U.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [hun, Finset.card_union_of_disjoint hd]; push_cast; ring
  have hptV₁ : ∀ x ∈ U, ((G.neighborFinset x ∩ W₁).card : ℤ) = ((G.neighborFinset x ∩ V₁).card : ℤ) := by
    intro x hx
    have hempty : G.neighborFinset x ∩ U = ∅ := cut_potential_independent_set_shift_bound_neighbor_inter_indep G hindep hx
    have hun : G.neighborFinset x ∩ V₁ = (G.neighborFinset x ∩ W₁) ∪ (G.neighborFinset x ∩ U) := by
      rw [← hW₁union, Finset.inter_union_distrib_left]
    rw [hun, hempty, Finset.union_empty]
  have hV₁split : ∑ x ∈ V₁, ((G.neighborFinset x ∩ V₂).card : ℤ)
      = ∑ x ∈ W₁, ((G.neighborFinset x ∩ V₂).card : ℤ) + ∑ x ∈ U, ((G.neighborFinset x ∩ V₂).card : ℤ) := by
    rw [← hW₁union, Finset.sum_union hdisj_sdiff]
  have hW₂pt : ∑ x ∈ W₁, ((G.neighborFinset x ∩ W₂).card : ℤ)
      = ∑ x ∈ W₁, ((G.neighborFinset x ∩ V₂).card : ℤ) + ∑ x ∈ W₁, ((G.neighborFinset x ∩ U).card : ℤ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => hptW₂ x)
  have hcommnat : (G.interedges W₁ U).card = (G.interedges U W₁).card :=
    @Rel.card_interedges_comm V G.Adj _ G.symm W₁ U
  have hcomm : ∑ x ∈ W₁, ((G.neighborFinset x ∩ U).card : ℤ)
      = ∑ x ∈ U, ((G.neighborFinset x ∩ W₁).card : ℤ) := by
    rw [show ∑ x ∈ W₁, ((G.neighborFinset x ∩ U).card : ℤ) = ((G.interedges W₁ U).card : ℤ) from (cut_potential_independent_set_shift_bound_card_interedges_eq_sum_int G W₁ U).symm,
        show ∑ x ∈ U, ((G.neighborFinset x ∩ W₁).card : ℤ) = ((G.interedges U W₁).card : ℤ) from (cut_potential_independent_set_shift_bound_card_interedges_eq_sum_int G U W₁).symm,
        hcommnat]
  have hW₁pt : ∑ x ∈ U, ((G.neighborFinset x ∩ W₁).card : ℤ) = ∑ x ∈ U, ((G.neighborFinset x ∩ V₁).card : ℤ) :=
    Finset.sum_congr rfl hptV₁
  have hdiff : ((G.interedges V₁ V₂).card : ℤ) - ((G.interedges W₁ W₂).card : ℤ)
      = ∑ x ∈ U, (((G.neighborFinset x ∩ V₂).card : ℤ) - ((G.neighborFinset x ∩ V₁).card : ℤ)) := by
    rw [cut_potential_independent_set_shift_bound_card_interedges_eq_sum_int G V₁ V₂,
        cut_potential_independent_set_shift_bound_card_interedges_eq_sum_int G W₁ W₂]
    have hsub := Finset.sum_sub_distrib (s := U)
      (f := fun x => ((G.neighborFinset x ∩ V₂).card : ℤ))
      (g := fun x => ((G.neighborFinset x ∩ V₁).card : ℤ))
    linarith [hV₁split, hW₂pt, hcomm, hW₁pt, hsub]
  have hbound : ∀ x ∈ U, (((G.neighborFinset x ∩ V₂).card : ℤ) - ((G.neighborFinset x ∩ V₁).card : ℤ)) ≤ (k : ℤ) - 1 - 2 * (d : ℤ) := by
    intro x hx
    have hsplit := cut_potential_independent_set_shift_bound_degree_split G hdisj hcover x
    have hdegx : G.degree x ≤ k - 1 := le_trans (SimpleGraph.degree_le_maxDegree G x) hdeg
    have hn1 : d ≤ (G.neighborFinset x ∩ V₁).card := hdegU x hx
    have hs : ((G.neighborFinset x ∩ V₁).card : ℤ) + ((G.neighborFinset x ∩ V₂).card : ℤ) = (G.degree x : ℤ) := by
      rw [← hsplit]; push_cast; ring
    have hdx : (G.degree x : ℤ) ≤ (k : ℤ) - 1 := by
      have h1 : (G.degree x : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by exact_mod_cast hdegx
      have h2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      linarith [h1, h2]
    have hn1z : (d : ℤ) ≤ ((G.neighborFinset x ∩ V₁).card : ℤ) := by exact_mod_cast hn1
    linarith
  have hΔe : ((G.interedges V₁ V₂).card : ℤ) - ((G.interedges W₁ W₂).card : ℤ) ≤ (U.card : ℤ) * ((k : ℤ) - 1 - 2 * (d : ℤ)) := by
    rw [hdiff]
    calc ∑ x ∈ U, (((G.neighborFinset x ∩ V₂).card : ℤ) - ((G.neighborFinset x ∩ V₁).card : ℤ))
        ≤ ∑ x ∈ U, ((k : ℤ) - 1 - 2 * (d : ℤ)) := Finset.sum_le_sum hbound
      _ = (U.card : ℤ) * ((k : ℤ) - 1 - 2 * (d : ℤ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hmax' := hmax W₁ W₂ hdisjW₁W₂ hcoverW hneW₁ hneW₂
  simp only [cut_potential] at hmax'
  have hcardW₁ : (W₁.card : ℤ) = (V₁.card : ℤ) - (U.card : ℤ) := by
    have hle : U.card ≤ V₁.card := Finset.card_le_card hUV₁
    rw [hW₁def, Finset.card_sdiff, Finset.inter_eq_left.mpr hUV₁, Nat.cast_sub hle]
  have hcardW₂ : (W₂.card : ℤ) = (V₂.card : ℤ) + (U.card : ℤ) := by
    rw [hW₂def, Finset.card_union_of_disjoint hdisjV₂U]; push_cast; ring
  rw [hcardW₁, hcardW₂] at hmax'
  have hmz : (0:ℤ) ≤ (m:ℤ) := by exact_mod_cast Nat.zero_le m
  have hUz : (0:ℤ) < (U.card:ℤ) := by
    have := Finset.card_pos.mpr hneU
    exact_mod_cast this
  have hcardV : (V₁.card:ℤ) + (V₂.card:ℤ) = (k:ℤ)*(m:ℤ) := by
    have h1 : V₁.card + V₂.card = k * m := by
      rw [← Finset.card_union_of_disjoint hdisj, hcover, Finset.card_univ, hcard]
    have h2 := h1
    linarith [h2]
  have hmul : (m:ℤ) * (((G.interedges V₁ V₂).card:ℤ) - ((G.interedges W₁ W₂).card:ℤ))
      ≤ (m:ℤ) * ((U.card:ℤ) * ((k:ℤ)-1-2*(d:ℤ))) :=
    mul_le_mul_of_nonneg_left hΔe hmz
  have key : (0:ℤ) ≤ (U.card:ℤ) * ((m:ℤ)*((k:ℤ)-1-2*(d:ℤ)) + ((V₁.card:ℤ)-(V₂.card:ℤ)) - (U.card:ℤ)) := by
    nlinarith [hmax', hmul]
  have keyE : (0:ℤ) ≤ (m:ℤ)*((k:ℤ)-1-2*(d:ℤ)) + ((V₁.card:ℤ)-(V₂.card:ℤ)) - (U.card:ℤ) :=
    nonneg_of_mul_nonneg_right key hUz
  nlinarith [keyE, hcardV]
