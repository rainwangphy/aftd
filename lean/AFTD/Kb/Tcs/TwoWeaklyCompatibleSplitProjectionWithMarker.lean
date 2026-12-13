import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible

/-!
# two_weakly_compatible_split_projection_with_marker

Topic: combinatorics   Node: b482fdce19e5

Provenance: helper lemma. Induction step for two_weakly_compatible_split_system_quadratic_bound (OP-2807), using the partition estimate in two_weakly_compatible_split_crossing_bound.

For any 2-weakly compatible family S of subsets of Fin n, and U a proper subset of Fin n, the members contained in U or with complement contained in U can be represented without loss of cardinality in a 2-weakly compatible family on |U|+1 labels.
-/

def two_weakly_compatible_split_projection_with_marker_pullback {m n : ℕ}
    (e : Fin m → Fin n) (C : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun x => e x ∈ C)

@[simp]
lemma two_weakly_compatible_split_projection_with_marker_mem_pullback {m n : ℕ}
    (e : Fin m → Fin n) (C : Finset (Fin n)) (x : Fin m) :
    x ∈ two_weakly_compatible_split_projection_with_marker_pullback e C ↔ e x ∈ C := by
  simp [two_weakly_compatible_split_projection_with_marker_pullback]

lemma two_weakly_compatible_split_projection_with_marker_pullback_compat {m n : ℕ}
    {S : Finset (Finset (Fin n))} (hS : split_sides_two_weakly_compatible S)
    (S₀ : Finset (Finset (Fin n))) (hsub : S₀ ⊆ S)
    (e : Fin m → Fin n) (he : Function.Injective e) :
    split_sides_two_weakly_compatible (S₀.image (two_weakly_compatible_split_projection_with_marker_pullback e)) := by
  intro ⟨p, q, A, hpq, hpA, hqA, hA, h_wit⟩
  apply hS
  refine ⟨e p, e q, A.image e, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => hpq (he h)
  · intro hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨a, ha, hea⟩
    exact hpA (he hea ▸ ha)
  · intro hq
    rw [Finset.mem_image] at hq
    rcases hq with ⟨a, ha, hea⟩
    exact hqA (he hea ▸ ha)
  · rw [Finset.card_image_of_injective A he, hA]
  · intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨a, ha, rfl⟩
    rcases h_wit a ha with ⟨B', hB', hsame', htr'⟩
    rw [Finset.mem_image] at hB'
    rcases hB' with ⟨B, hB, rfl⟩
    refine ⟨B, hsub hB, ?_, ?_⟩
    · simp only [two_weakly_compatible_split_projection_with_marker_mem_pullback] at hsame'
      exact hsame'
    · intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨b, hb, rfl⟩
      simp only [two_weakly_compatible_split_projection_with_marker_mem_pullback] at htr'
      rw [htr' b hb]
      exact he.eq_iff.symm

lemma two_weakly_compatible_split_projection_with_marker_inj {n : ℕ} {U : Finset (Fin n)} {z : Fin n} (hz : z ∉ U)
    {C₁ C₂ : Finset (Fin n)}
    (h₁ : C₁ ⊆ U ∨ C₁ᶜ ⊆ U) (h₂ : C₂ ⊆ U ∨ C₂ᶜ ⊆ U)
    (heq : ∀ x ∈ insert z U, x ∈ C₁ ↔ x ∈ C₂) :
    C₁ = C₂ := by
  ext x
  by_cases hx : x ∈ U
  · exact heq x (Finset.mem_insert_of_mem hx)
  · have hz_iff : z ∈ C₁ ↔ z ∈ C₂ := heq z (Finset.mem_insert_self z U)
    by_cases hz1 : z ∈ C₁
    · have hz2 : z ∈ C₂ := hz_iff.mp hz1
      have hc1 : ¬ C₁ ⊆ U := fun h => hz (h hz1)
      have hc2 : ¬ C₂ ⊆ U := fun h => hz (h hz2)
      have h1' : C₁ᶜ ⊆ U := h₁.resolve_left hc1
      have h2' : C₂ᶜ ⊆ U := h₂.resolve_left hc2
      have hx1 : x ∈ C₁ := by
        by_contra h
        have : x ∈ C₁ᶜ := Finset.mem_compl.mpr h
        exact hx (h1' this)
      have hx2 : x ∈ C₂ := by
        by_contra h
        have : x ∈ C₂ᶜ := Finset.mem_compl.mpr h
        exact hx (h2' this)
      simp [hx1, hx2]
    · have hz2 : z ∉ C₂ := fun h => hz1 (hz_iff.mpr h)
      have hc1 : ¬ C₁ᶜ ⊆ U := fun h => hz (h (Finset.mem_compl.mpr hz1))
      have hc2 : ¬ C₂ᶜ ⊆ U := fun h => hz (h (Finset.mem_compl.mpr hz2))
      have h1' : C₁ ⊆ U := h₁.resolve_right hc1
      have h2' : C₂ ⊆ U := h₂.resolve_right hc2
      have hx1 : x ∉ C₁ := fun h => hx (h1' h)
      have hx2 : x ∉ C₂ := fun h => hx (h2' h)
      simp [hx1, hx2]

theorem two_weakly_compatible_split_projection_with_marker {n : ℕ} (S : Finset (Finset (Fin n)))
    (h : split_sides_two_weakly_compatible S)
    (U : Finset (Fin n)) (hu : U.card < n) :
    ∃ T : Finset (Finset (Fin (U.card + 1))), split_sides_two_weakly_compatible T ∧
      (S.filter fun C => C ⊆ U ∨ Cᶜ ⊆ U).card ≤ T.card := by
  have hz_ex : ∃ z : Fin n, z ∉ U := by
    by_contra! h_all
    have : U = Finset.univ := Finset.eq_univ_of_forall h_all
    have hc : U.card = n := by simp [this]
    omega
  rcases hz_ex with ⟨z, hz⟩
  have hcard : (insert z U).card = U.card + 1 := Finset.card_insert_of_notMem hz
  let eqv := (insert z U).equivFinOfCardEq hcard
  let e : Fin (U.card + 1) → Fin n := fun i => (eqv.symm i).1
  have he_inj : Function.Injective e := by
    intro a b hab
    have : eqv.symm a = eqv.symm b := Subtype.ext hab
    exact eqv.symm.injective this
  have he_surj : ∀ x ∈ insert z U, ∃ i, e i = x := by
    intro x hx
    use eqv ⟨x, hx⟩
    simp [e]
  let S₀ := S.filter fun C => C ⊆ U ∨ Cᶜ ⊆ U
  let T := S₀.image (two_weakly_compatible_split_projection_with_marker_pullback e)
  refine ⟨T, ?_, ?_⟩
  · exact two_weakly_compatible_split_projection_with_marker_pullback_compat h S₀ (Finset.filter_subset _ S) e he_inj
  · have hinj : Set.InjOn (two_weakly_compatible_split_projection_with_marker_pullback e) S₀ := by
      intro C₁ hC₁ C₂ hC₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hC₁ hC₂
      apply two_weakly_compatible_split_projection_with_marker_inj hz hC₁.2 hC₂.2
      intro x hx
      rcases he_surj x hx with ⟨i, rfl⟩
      have : i ∈ two_weakly_compatible_split_projection_with_marker_pullback e C₁ ↔
             i ∈ two_weakly_compatible_split_projection_with_marker_pullback e C₂ := by rw [heq]
      simpa using this
    rw [Finset.card_image_of_injOn hinj]
