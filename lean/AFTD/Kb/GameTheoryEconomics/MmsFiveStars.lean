import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsFiveStarBound

/-!
# mms_five_stars

Topic: fair_division   Node: 4d904cd327db

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

If five intersecting simple graphs on five vertices cover each edge at least twice, their centers can be assigned bijectively and each graph contains the corresponding full star.
-/

theorem mms_five_stars (S : Fin 5 → Fin 5 → Finset (Fin 5))
    (hn : ∀ i x, x ∉ S i x)
    (hs : ∀ i x y, y ∈ S i x → x ∈ S i y)
    (hp : ∀ i x y u v, y ∈ S i x → v ∈ S i u → x = u ∨ x = v ∨ y = u ∨ y = v)
    (hd : ∀ x y, x ≠ y → ∃ i j, i ≠ j ∧ y ∈ S i x ∧ y ∈ S j x) :
    ∃ f : Fin 5 → Fin 5, Function.Injective f ∧ ∀ i y, f i ≠ y → y ∈ S i (f i) := by
  classical
  let D := fun i => ∑ x, (S i x).card
  have hD (i) : D i ≤ 8 := by
    by_contra! he
    have h := (mms_five_star_bound (S i) (hn i) (hs i) (hp i) he.le).1
    change 8 < ∑ x, (S i x).card at he
    omega
  have hsum : 40 ≤ ∑ i, D i := by
    let b := fun i x y => if y ∈ S i x then 1 else (0 : ℕ)
    have hb (x y) (he : x ≠ y) : 2 ≤ ∑ i, b i x y := by
      obtain ⟨i,j,hij,hi,hj⟩ := hd x y he
      have h := Finset.sum_le_sum_of_subset
        (f := fun i => b i x y) (Finset.subset_univ ({i,j} : Finset (Fin 5)))
      rw [Finset.sum_pair hij] at h
      simpa [b,hi,hj] using h
    have hrow (x) : 8 ≤ ∑ i, (S i x).card := by
      have eq (i) : (S i x).card = ∑ y, b i x y := by
        simp [b]
      simp_rw [eq]
      rw [Finset.sum_comm]
      calc
        8 = ∑ _y ∈ Finset.univ.erase x, 2 := by simp
        _ ≤ ∑ y ∈ Finset.univ.erase x, ∑ i, b i x y := by
          apply Finset.sum_le_sum
          intro y hy
          exact hb x y (Finset.mem_erase.mp hy).1.symm
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    unfold D
    rw [Finset.sum_comm]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun x _ => hrow x)
  have hfull (i) : 8 ≤ D i := by
    by_contra! he
    have strict := Finset.sum_lt_sum (s := Finset.univ) (fun x _ => hD x)
      ⟨i,Finset.mem_univ i,he⟩
    simp at strict
    omega
  choose f hf using fun i => (mms_five_star_bound (S i) (hn i) (hs i) (hp i) (hfull i)).2
  refine ⟨f,?_,fun i y ne => (hf i _ _).mpr ⟨ne,Or.inl rfl⟩⟩
  apply Finite.injective_iff_surjective.mpr
  intro x
  by_contra nx
  have h (y : Fin 5) (hy : x ≠ y) :
      2 ≤ (Finset.univ.filter fun i => f i = y).card := by
    obtain ⟨i,j,hij,hi,hj⟩ := hd x y hy
    have aux (i) (hi : y ∈ S i x) : f i = y :=
      ((hf i x y |>.mp hi).2.resolve_left (fun he => nx ⟨i,he.symm⟩)).symm
    exact Finset.one_lt_card.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,aux _ hi⟩,j,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _,aux _ hj⟩,hij⟩
  have htot : (∑ y, (Finset.univ.filter fun i => f i = y).card) = 5 := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  have hbad : 8 ≤ (∑ y, (Finset.univ.filter fun i => f i = y).card) := by
    calc
      8 = ∑ _y ∈ Finset.univ.erase x, 2 := by simp
      _ ≤ ∑ y ∈ Finset.univ.erase x, (Finset.univ.filter fun i => f i = y).card :=
        Finset.sum_le_sum fun y hy => h y (Finset.mem_erase.mp hy).1.symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega
