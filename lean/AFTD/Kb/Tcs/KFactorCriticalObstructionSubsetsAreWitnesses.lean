import AFTD.Prelude

/-!
# k_factor_critical_obstruction_subsets_are_witnesses

Topic: graphs   Node: 1afed0ca6dee

Provenance: helper lemma. arXiv:2612.38865 Lemma 2

In a finite simple graph G, if a vertex set T satisfies k ≤ |T| and |T| - k + 2 ≤ o(G - T), then for every k-element subset S ⊆ T, the induced subgraph on the complement of S has no perfect matching.
-/

/-- Every k-subset of an obstruction set T with o(G - T) ≥ |T| - k + 2 is a witness. -/
theorem k_factor_critical_obstruction_subsets_are_witnesses
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (T : Finset V) (hT_card : k ≤ T.card)
    (hT_odd : T.card - k + 2 ≤ (G.induce (T : Set V)ᶜ).oddComponents.ncard)
    (S : Finset V) (hS_sub : S ⊆ T) (hS_card : S.card = k) :
    ¬ ∃ M : (G.induce (S : Set V)ᶜ).Subgraph, M.IsPerfectMatching := by
  rintro ⟨Mt, hMt⟩
  let ι : ↥(T : Set V)ᶜ → ↥(S : Set V)ᶜ := fun a => ⟨a.1, fun haS => a.2 (hS_sub haS)⟩
  have hι : Function.Injective ι := by
    intro a b hab
    have : (ι a).1 = (ι b).1 := congrArg Subtype.val hab
    exact Subtype.ext this
  have hkey : ∀ c ∈ (G.induce (T : Set V)ᶜ).oddComponents,
      ∃ b : ↥(S : Set V)ᶜ, b.1 ∈ T ∧ ∃ a ∈ c.supp, Mt.Adj (ι a) b := by
    intro c hc
    by_contra hno
    push Not at hno
    let C : Set ↥(S : Set V)ᶜ := ι '' c.supp
    have hmatch : (Mt.induce C).IsMatching := by
      intro x hx
      obtain ⟨a', ha', rfl⟩ := hx
      obtain ⟨b, hab, huniq⟩ := hMt.1 (hMt.2 (ι a'))
      have hbT : b.1 ∉ T := fun h => hno b h a' ha' hab
      let b' : ↥(T : Set V)ᶜ := ⟨b.1, hbT⟩
      have hGSadj : (G.induce (S : Set V)ᶜ).Adj (ι a') b := hab.adj_sub
      have hGTadj : (G.induce (T : Set V)ᶜ).Adj a' b' := by
        simpa using hGSadj
      have hbc : b' ∈ c.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha' ⊢
        rw [← ha']
        exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hGTadj).symm
      have hbι : ι b' = b := Subtype.ext rfl
      refine ⟨b, ⟨⟨a', ha', rfl⟩, ⟨b', hbc, hbι⟩, hab⟩, fun y hy => huniq y hy.2.2⟩
    have hfin : Fintype (Mt.induce C).verts := Fintype.ofFinite _
    have he := hmatch.even_card
    rw [← Set.ncard_eq_toFinset_card'] at he
    have hC : (Mt.induce C).verts.ncard = c.supp.ncard := by
      show C.ncard = _
      exact Set.ncard_image_of_injective _ hι
    rw [hC] at he
    exact (Nat.not_even_iff_odd.mpr hc) he
  let f : (G.induce (T : Set V)ᶜ).ConnectedComponent → V := fun c =>
    if h : c ∈ (G.induce (T : Set V)ᶜ).oddComponents then ((hkey c h).choose).1 else c.out.1
  have hf : ∀ c ∈ (G.induce (T : Set V)ᶜ).oddComponents, f c ∈ (((T \ S : Finset V) : Set V)) := by
    intro c hc
    simp only [f, dif_pos hc, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe]
    exact ⟨(hkey c hc).choose_spec.1, (hkey c hc).choose.2⟩
  have hinj : Set.InjOn f (G.induce (T : Set V)ᶜ).oddComponents := by
    intro c1 hc1 c2 hc2 heq
    obtain ⟨-, a1, ha1, hm1⟩ := (hkey c1 hc1).choose_spec
    obtain ⟨-, a2, ha2, hm2⟩ := (hkey c2 hc2).choose_spec
    have e : (hkey c1 hc1).choose = (hkey c2 hc2).choose := by
      apply Subtype.ext
      have := heq
      simp only [f, dif_pos hc1, dif_pos hc2] at this
      exact this
    rw [e] at hm1
    have hw : (hkey c2 hc2).choose ∈ Mt.verts := Mt.edge_vert hm1.symm
    have h12 : ι a1 = ι a2 := (hMt.1 hw).unique hm1.symm hm2.symm
    have : a1 = a2 := hι h12
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha1 ha2
    rw [← ha1, ← ha2, this]
  have hle := Set.ncard_le_ncard_of_injOn f hf hinj
  rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset hS_sub, hS_card] at hle
  omega
