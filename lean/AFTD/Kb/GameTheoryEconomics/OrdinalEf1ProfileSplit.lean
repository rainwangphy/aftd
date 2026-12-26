import AFTD.Prelude

/-!
# ordinal_ef1_profile_split

Topic: fair_division   Node: 39108c6ab0a4

Provenance: helper lemma. OP-4471, IN-2772. Helper for op_4471_simultaneous_recourse_tradeoff. Compare arXiv:2410.23416, Lemma 5. Here the proof uses a matching between the two sets of rank pairs.

For even m and any two rankings of m goods, there exists a two-owner allocation splitting every consecutive rank pair in each ranking.
-/

theorem ordinal_ef1_profile_split {m : ℕ} (he : Even m) (π σ : Equiv.Perm (Fin m)) :
    ∃ a : Fin m → Fin 2,
      (∀ (i : ℕ) (hi : 2*i+1 < m), a (π ⟨2*i, by omega⟩) ≠ a (π ⟨2*i+1, hi⟩)) ∧
      (∀ (i : ℕ) (hi : 2*i+1 < m), a (σ ⟨2*i, by omega⟩) ≠ a (σ ⟨2*i+1, hi⟩)) := by
  classical
  have hm : m / 2 * 2 = m := by obtain ⟨k, hk⟩ := he; omega
  let E : Fin (m / 2) × Fin 2 ≃ Fin m := finProdFinEquiv.trans (finCongr hm)
  let B := fun (ρ : Equiv.Perm (Fin m)) => E.trans ρ
  let F := (B π).trans (B σ).symm
  -- The neighbors of a pair are the pairs in the other order containing either good.
  let N := fun i : Fin (m / 2) => Finset.univ.image (fun b : Fin 2 => (F (i, b)).1)
  have cover (s : Finset (Fin (m / 2))) : s.card ≤ (s.biUnion N).card := by
    have bound : (s ×ˢ (Finset.univ : Finset (Fin 2))).card ≤
        ((s.biUnion N) ×ˢ (Finset.univ : Finset (Fin 2))).card := by
      refine Finset.card_le_card_of_injOn F ?_ F.injective.injOn
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
        ⟨p.1, (Finset.mem_product.mp hp).1, Finset.mem_image.mpr
          ⟨p.2, Finset.mem_univ _, rfl⟩⟩, Finset.mem_univ _⟩
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at bound
    omega
  obtain ⟨f, hf, hN⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp cover
  have sel (i : Fin (m / 2)) : ∃ b : Fin 2, (F (i, b)).1 = f i := by
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (hN i)
    exact ⟨b, hb⟩
  choose b hb using sel
  let g := fun i => B π (i, b i)
  let a := fun x : Fin m => if x ∈ Set.range g then (0 : Fin 2) else 1
  -- The selected goods meet every pair exactly once in each order.
  have split (ρ : Equiv.Perm (Fin m)) (d : Fin (m / 2) → Fin (m / 2))
      (hd : Function.Injective d) (hdg : ∀ i, ((B ρ).symm (g i)).1 = d i)
      (i : ℕ) (hi : 2*i+1 < m) :
      a (ρ ⟨2*i, by omega⟩) ≠ a (ρ ⟨2*i+1, hi⟩) := by
    let j : Fin (m / 2) := ⟨i, by omega⟩
    obtain ⟨k, hk⟩ := (Finite.surjective_of_injective hd) j
    let t := ((B ρ).symm (g k)).2
    have mem (c : Fin 2) : B ρ (j,c) ∈ Set.range g ↔ c = t := by
      constructor
      · rintro ⟨l, hl⟩
        have eq : (B ρ).symm (g l) = (j,c) := by rw [hl, Equiv.symm_apply_apply]
        have lk : l = k := hd ((hdg l).symm.trans ((congrArg Prod.fst eq).trans hk.symm))
        subst l
        exact (congrArg Prod.snd eq).symm
      · rintro rfl
        exact ⟨k, by
          apply (B ρ).symm.injective
          rw [Equiv.symm_apply_apply]
          exact Prod.ext ((hdg k).trans hk) rfl⟩
    have h0 : ρ ⟨2*i, by omega⟩ = B ρ (j, 0) := by
      refine congrArg ρ (show ⟨2*i, by omega⟩ = E (j, 0) from ?_)
      apply Fin.ext
      change 2*i = 0 + 2*i
      omega
    have h1 : ρ ⟨2*i+1, hi⟩ = B ρ (j, 1) := by
      refine congrArg ρ (show ⟨2*i+1, hi⟩ = E (j, 1) from ?_)
      apply Fin.ext
      change 2*i+1 = 1 + 2*i
      omega
    rw [h0, h1]
    simp only [a, mem]
    exact (show ∀ c : Fin 2, (if 0 = c then (0 : Fin 2) else 1) ≠
      (if 1 = c then (0 : Fin 2) else 1) by decide) t
  exact ⟨a, split π id Function.injective_id (by intro i; simp [g]), split σ f hf hb⟩
