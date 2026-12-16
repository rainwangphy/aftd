import AFTD.Prelude
import AFTD.Kb.Tcs.IsTernaryListFourCode
import AFTD.Kb.Tcs.IsTrifferentCode

/-!
# is_ternary_list_four_of_is_trifferent

Topic: information   Node: c78aad076f75

Provenance: helper lemma. Girardi, Della Fiore, Lami & Dalai, arXiv:2612.20309

Every ternary trifferent code is a ternary list-4 code.
-/

/-- Every trifferent code is list-4 on binary boxes. -/
theorem is_ternary_list_four_of_is_trifferent {n : ℕ} {C : Finset (Fin n → Fin 3)}
    (hC : IsTrifferentCode C) : IsTernaryListFourCode C := by
  intro B hB
  have hS2 : {x ∈ C | ∀ i : Fin n, x i ∈ B i}.card ≤ 2 := by
    by_contra h
    have hlt : 2 < {x ∈ C | ∀ i : Fin n, x i ∈ B i}.card := by omega
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hlt
    have hxC : x ∈ C := (Finset.mem_filter.mp hx).1
    have hyC : y ∈ C := (Finset.mem_filter.mp hy).1
    have hzC : z ∈ C := (Finset.mem_filter.mp hz).1
    have hxg : ∀ i : Fin n, x i ∈ B i := (Finset.mem_filter.mp hx).2
    have hyg : ∀ i : Fin n, y i ∈ B i := (Finset.mem_filter.mp hy).2
    have hzg : ∀ i : Fin n, z i ∈ B i := (Finset.mem_filter.mp hz).2
    refine hC x hxC y hyC z hzC hxy hyz hxz ?_
    intro i
    have hsub : ({x i, y i, z i} : Finset (Fin 3)) ⊆ B i := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact hxg i
      · exact hyg i
      · exact hzg i
    exact (Finset.card_le_card hsub).trans (le_of_eq (hB i))
  exact hS2.trans (by norm_num)
