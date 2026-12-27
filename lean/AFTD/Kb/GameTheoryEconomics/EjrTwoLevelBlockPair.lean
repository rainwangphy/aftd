import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.EjrTwoLevelBlockCore

/-!
# ejr_two_level_block_pair

Topic: social_choice   Node: e51deaba32a8

Provenance: original. Related work: OP-22, IN-3040. Disjoint groups covering the large claims, extending ejr_two_sizes_crossing_bound to early level two under an intersection condition. Compare the open problem arXiv:2007.01795 Q2, the adjacent result arXiv:2302.01989 Proposition 8 and arXiv:2612.35194 pp. 2–3. Motivated by experiments 83952–53, 83958, 84265. The early greedy obstruction in 83740 requires care with overlapping groups.

Let A be any approval profile on n voters and m candidates, n positive. Let a and b be integers with 0 < a ≤ b ≤ m. Suppose D is any finite set of pairs (s,H) of a natural number and a voter set, each satisfying sa>b with H a level-s b-cohesive group. Distinct pairs in D must have disjoint voter sets. Suppose that for every natural r with ra>b and every level-r b-cohesive group G there exists (s,H) in D with G meeting H and r≤s and at least one of the following conditions holds. Either sa≥2b, or r+2≤s, or both r<s and a|G∩H|≥n, or b|G∩H|≥rn. Then there are candidate sets U and V, U of size a contained in V, such that V is an EJR committee of size b and each level-r a-cohesive group for r equal to one or two has some voter approving at least r candidates in U.
-/

theorem ejr_two_level_block_pair {n m a b : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ m)
    (D : Finset (ℕ × Finset (Fin n)))
    (valid : ∀ e ∈ D, b < e.1*a ∧ is_ejr_cohesive_group A b e.1 e.2)
    (dis : ∀ e ∈ D, ∀ f ∈ D, e ≠ f → Disjoint e.2 f.2)
    (cover : ∀ r, b < r*a → ∀ G, is_ejr_cohesive_group A b r G →
      ∃ e ∈ D, (G ∩ e.2).Nonempty ∧ r ≤ e.1 ∧
        (2*b ≤ e.1*a ∨ r+2 ≤ e.1 ∨ (r < e.1 ∧ n ≤ (G ∩ e.2).card*a) ∨ r*n ≤ (G ∩ e.2).card*b)) :
    ∃ U V : Finset (Fin m), U.card = a ∧ U ⊆ V ∧ is_ejr_committee A b V ∧
      ∀ r, 1 ≤ r → r ≤ 2 → ∀ G, is_ejr_cohesive_group A a r G → ∃ i ∈ G, r ≤ (A i ∩ U).card := by
  have haux := ejr_two_level_block_core A hn ha hab Finset.univ D
    (fun e ed => ⟨(valid e ed).1,Finset.subset_univ _,(valid e ed).2⟩) dis
    (fun r big G _ => cover r big G)
  obtain ⟨U₀, V₀, hU₀V₀, hU₀card, hV₀card, hU₀group, hV₀group⟩ := haux
  simp only [Finset.card_univ, Fintype.card_fin] at hU₀card hV₀card
  have hU₀_le : U₀.card ≤ a := by
    have : U₀.card * n ≤ a * n := by rw [Nat.mul_comm a n]; exact hU₀card
    exact Nat.le_of_mul_le_mul_right this hn
  have hV₀_le : V₀.card ≤ b := by
    have : V₀.card * n ≤ b * n := by rw [Nat.mul_comm b n]; exact hV₀card
    exact Nat.le_of_mul_le_mul_right this hn
  have hV_univ : b ≤ (Finset.univ : Finset (Fin m)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact hb
  obtain ⟨V, hV₀V, -, hVcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ V₀) hV₀_le hV_univ
  have hU₀_sub_V : U₀ ⊆ V := hU₀V₀.trans hV₀V
  have haV : a ≤ V.card := by rw [hVcard]; exact hab
  obtain ⟨U, hU₀U, hUV, hUcard⟩ := Finset.exists_subsuperset_card_eq hU₀_sub_V hU₀_le haV
  refine ⟨U, V, hUcard, hUV, ⟨hVcard, ?_⟩, ?_⟩
  · intro ℓ hℓ G hG
    obtain ⟨i, hiG, hle⟩ := hV₀group ℓ hℓ G (Finset.subset_univ G) hG
    refine ⟨i, hiG, hle.trans ?_⟩
    exact Finset.card_le_card (Finset.inter_subset_inter_left hV₀V)
  · intro r hr1 hr2 G hG
    obtain ⟨i, hiG, hle⟩ := hU₀group r hr1 hr2 G (Finset.subset_univ G) hG
    refine ⟨i, hiG, hle.trans ?_⟩
    exact Finset.card_le_card (Finset.inter_subset_inter_left hU₀U)
