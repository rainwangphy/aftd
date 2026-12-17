import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIs2colorable
import AFTD.Kb.Tcs.MatroidHasCoherent2Coloring

/-!
# coherent_2_coloring_of_singleton_eq

Topic: combinatorics   Node: 5b05e8413580

Provenance: original. Related work: arXiv:2612.26857 Sec. 2.2

Let $M$ be a matroid on ground set $E$ and let $x \in E$. If $E \setminus \{x\}$ can be partitioned into two independent sets of $M$, then $M$ admits a coherent 2-coloring with respect to $\{x\}$ and $\{x\}$.
-/

/-- When the singleton exceptions coincide (x = y), 2-colorability of E \ {x} implies the existence of a coherent 2-coloring. -/
theorem coherent_2_coloring_of_singleton_eq {α : Type*} (M : Matroid α)
    (x : α) (hx : x ∈ M.E)
    (hx_col : matroid_is_2colorable M (M.E \ {x})) :
    matroid_has_coherent_2_coloring M x x := by
  rcases hx_col with ⟨I₁, I₂, hunion, hdisj, hI₁, hI₂⟩
  have hxI₁ : x ∉ I₁ := by
    intro h
    have hmem : x ∈ M.E \ ({x} : Set α) := by
      rw [← hunion]
      exact Or.inl h
    have hnot : x ∉ ({x} : Set α) := (Set.mem_sdiff x).mp hmem |>.2
    exact hnot (Set.mem_singleton x)
  have hxI₂ : x ∉ I₂ := by
    intro h
    have hmem : x ∈ M.E \ ({x} : Set α) := by
      rw [← hunion]
      exact Or.inr h
    have hnot : x ∉ ({x} : Set α) := (Set.mem_sdiff x).mp hmem |>.2
    exact hnot (Set.mem_singleton x)
  have hI₁_diff : (I₁ ∪ ({x} : Set α)) \ {x} = I₁ := by
    ext z
    constructor
    · intro hz
      rcases hz with ⟨hz1, hznot⟩
      rcases hz1 with hzI₁ | hzx
      · exact hzI₁
      · exact absurd (by simpa using hzx) hznot
    · intro hzI₁
      refine ⟨Or.inl hzI₁, ?_⟩
      intro hzx
      have hz_eq : z = x := by simpa using hzx
      exact hxI₁ (hz_eq ▸ hzI₁)
  have hI₂_diff : I₂ \ ({x} : Set α) = I₂ := by
    ext z
    constructor
    · intro hz
      exact hz.1
    · intro hzI₂
      refine ⟨hzI₂, ?_⟩
      intro hzx
      have hz_eq : z = x := by simpa using hzx
      exact hxI₂ (hz_eq ▸ hzI₂)
  refine ⟨I₁ ∪ {x}, I₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      (I₁ ∪ ({x} : Set α)) ∪ I₂ = (I₁ ∪ I₂) ∪ {x} := by ac_rfl
      _ = (M.E \ {x}) ∪ {x} := by rw [hunion]
      _ = M.E := by
        ext z
        constructor
        · intro hz
          rcases hz with hz | hzx
          · exact ((Set.mem_sdiff z).mp hz).1
          · have hz_eq : z = x := by simpa using hzx
            rw [hz_eq]
            exact hx
        · intro hzE
          by_cases hzx : z = x
          · right
            simpa using hzx
          · left
            exact (Set.mem_sdiff z).mpr ⟨hzE, by simpa using hzx⟩
  · rw [Set.disjoint_left]
    intro z hz1 hz2
    have hznot : z ≠ x := by
      have hmem : z ∈ M.E \ ({x} : Set α) := by
        rw [← hunion]
        exact Or.inr hz2
      have hnot : z ∉ ({x} : Set α) := (Set.mem_sdiff z).mp hmem |>.2
      simpa using hnot
    have hzI₁ : z ∈ I₁ := by
      rcases hz1 with hzI₁ | hzx
      · exact hzI₁
      · exact absurd (by simpa using hzx) hznot
    exact ((Set.disjoint_left.mp hdisj) hzI₁) hz2
  · rw [hI₁_diff]
    exact hI₁
  · rw [hI₁_diff]
    exact hI₁
  · rw [hI₂_diff]
    exact hI₂
  · rw [hI₂_diff]
    exact hI₂
