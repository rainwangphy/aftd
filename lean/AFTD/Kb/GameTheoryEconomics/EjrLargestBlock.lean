import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_largest_block

Topic: social_choice   Node: b1cdfb071f7d

Provenance: helper lemma. OP-22, arXiv:2007.01795, open question 2. Greedy cohesive groups for one size and the adjacent pair result arXiv:2302.01989, Proposition 8, motivate using nested cores at several sizes.

Among all positive demands of t-cohesive groups inside a voter subset S, if at least one is feasible and there is a positive number of voters, one can maximize the demand and then maximize the size of its group. Such a group is nonempty.
-/

open Finset in

theorem ejr_largest_block {n m t : ℕ} (A : Fin n → Finset (Fin m))
    (S : Finset (Fin n)) (hn : 0 < n)
    (h : ∃ l, 1 ≤ l ∧ ∃ G ⊆ S, is_ejr_cohesive_group A t l G) :
    ∃ (L : ℕ) (G : Finset (Fin n)), 1 ≤ L ∧ G ⊆ S ∧ G.Nonempty ∧
      is_ejr_cohesive_group A t L G ∧
      ∀ r, 1 ≤ r → ∀ H ⊆ S, is_ejr_cohesive_group A t r H →
        r ≤ L ∧ (r = L → H.card ≤ G.card) := by
  classical
  let levels := (Icc 1 m).filter fun l => ∃ G ⊆ S, is_ejr_cohesive_group A t l G
  have feasible (r : ℕ) (hr : 1 ≤ r) (H : Finset (Fin n)) (hs : H ⊆ S)
      (hc : is_ejr_cohesive_group A t r H) : r ∈ levels := by
    have bound : r ≤ m := hc.2.trans ((card_le_univ _).trans (by simp))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr,bound⟩, H,hs,hc⟩
  obtain ⟨l,hl,B,hB,coB⟩ := h
  obtain ⟨L,hL,top⟩ := levels.exists_max_image id ⟨l,feasible l hl B hB coB⟩
  obtain ⟨hI,C,hC,coC⟩ := mem_filter.mp hL
  let blocks := S.powerset.filter (is_ejr_cohesive_group A t L)
  have nonempty : blocks.Nonempty := ⟨C,mem_filter.mpr ⟨mem_powerset.mpr hC,coC⟩⟩
  obtain ⟨G,hG,largest⟩ := blocks.exists_max_image Finset.card nonempty
  obtain ⟨hsub,coG⟩ := mem_filter.mp hG
  have pos := (mem_Icc.mp hI).1
  have ne : G.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro empty
    have lower : 0 < G.card * t := lt_of_lt_of_le (Nat.mul_pos pos hn) coG.1
    simp [empty] at lower
  refine ⟨L,G,pos,mem_powerset.mp hsub,ne,coG,?_⟩
  intro r hr H hs hc
  refine ⟨top r (feasible r hr H hs hc), ?_⟩
  intro eq
  subst r
  exact largest H (mem_filter.mpr ⟨mem_powerset.mpr hs,hc⟩)
