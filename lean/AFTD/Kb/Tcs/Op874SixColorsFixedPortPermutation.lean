import AFTD.Prelude

/-!
# op874_six_colors_fixed_port_permutation

Topic: graphs   Node: d2c2c2db6e62

Provenance: helper lemma. Local-state compatibility reduction for OP-874, https://arxiv.org/abs/2610.41950, Section 2.

Two injective internal triples avoiding the same injective external triple in six colors and agreeing at one port differ by a permutation fixing that port.
-/

theorem op874_six_colors_fixed_port_permutation
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (hΩ : Fintype.card Ω = 6)
    (ext f g : Fin 3 → Ω) (p : Fin 3)
    (hext : Function.Injective ext) (hf : Function.Injective f) (hg : Function.Injective g)
    (hfavoid : ∀ i j, f i ≠ ext j) (hgavoid : ∀ i j, g i ≠ ext j)
    (hfixed : f p = g p) :
    ∃ σ : Equiv.Perm (Fin 3), σ p = p ∧ ∀ i, g i = f (σ i) := by
  let A : Finset Ω := Finset.univ.image ext
  let B : Finset Ω := Finset.univ.image f
  have hA : A.card = 3 := by
    simp [A, Finset.card_image_of_injective _ hext]
  have hB : B.card = 3 := by
    simp [B, Finset.card_image_of_injective _ hf]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨i, -, hi⟩
    rcases Finset.mem_image.mp hxB with ⟨j, -, hj⟩
    exact hfavoid j i (hj.trans hi.symm)
  have hunion_card : (A ∪ B).card = 6 := by
    rw [Finset.card_union_of_disjoint hdisj, hA, hB]
  have huniv : A ∪ B = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hunion_card, hΩ]
  have hg_mem_B : ∀ i, g i ∈ B := by
    intro i
    have hmem : g i ∈ A ∪ B := by
      rw [huniv]
      exact Finset.mem_univ _
    rcases Finset.mem_union.mp hmem with h | h
    · rcases Finset.mem_image.mp h with ⟨j, -, hj⟩
      exact False.elim (hgavoid i j hj.symm)
    · exact h
  let σ : Fin 3 → Fin 3 := fun i => Function.invFun f (g i)
  have hσi : ∀ i, f (σ i) = g i := by
    intro i
    change f (Function.invFun f (g i)) = g i
    apply Function.invFun_eq
    rcases Finset.mem_image.mp (hg_mem_B i) with ⟨j, -, hj⟩
    exact ⟨j, hj⟩
  have hσp : σ p = p := by
    apply hf
    rw [hσi p, hfixed]
  have hσinj : Function.Injective σ := by
    intro i j hij
    apply hg
    calc
      g i = f (σ i) := (hσi i).symm
      _ = f (σ j) := by rw [hij]
      _ = g j := hσi j
  have hbij : Function.Bijective σ := by
    exact (Fintype.bijective_iff_injective_and_card σ).2 ⟨hσinj, rfl⟩
  refine ⟨Equiv.ofBijective σ hbij, ?_, ?_⟩
  · rw [Equiv.ofBijective_apply]
    exact hσp
  · intro i
    rw [Equiv.ofBijective_apply]
    exact (hσi i).symm
