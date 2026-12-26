import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubelectoratePerfectRepresentation

/-!
# perfect_representation_six_forced_committee

Topic: social_choice   Node: 31501fcfc269

Provenance: helper lemma. arXiv:2612.37812, Proof 5.18 of Theorem 5.17, perfect representation part.

On six voters in a twelve-voter approval profile with four candidates, let W be a perfectly representing three-member committee {x,y,z}. If two voters approve only x, a third approves exactly x and z, and some voter approves only y, then the perfectly representing three-member committees are exactly W.
-/

theorem perfect_representation_six_forced_committee
    (P : Fin 12 → Finset (Fin 4)) (S : Finset (Fin 12)) (W : Finset (Fin 4))
    (x y z : Fin 4) (i j l t : Fin 12)
    (data : S.card = 6 ∧ W = {x,y,z} ∧
      i ∈ S ∧ j ∈ S ∧ l ∈ S ∧ t ∈ S ∧ ({i,j,l} : Finset (Fin 12)).card = 3 ∧
      P i = {x} ∧ P j = {x} ∧ P l = {x,z} ∧ P t = {y})
    (ok : subelectorate_perfect_representation P S 3 W) :
    ∀ U, subelectorate_perfect_representation P S 3 U ↔ U = W := by
  rintro U
  refine ⟨?_, fun h => h.symm ▸ ok⟩
  rintro ⟨hu, f, h, quota⟩
  obtain ⟨hs, hw, hi, hj, hl, ht, hc, pi, pj, pl, pt⟩ := data
  have fi : f i = x := Finset.mem_singleton.mp (pi ▸ (h i hi).2)
  have fj : f j = x := Finset.mem_singleton.mp (pj ▸ (h j hj).2)
  have ft : f t = y := Finset.mem_singleton.mp (pt ▸ (h t ht).2)
  have hx : x ∈ U := fi ▸ (h i hi).1
  have hy : y ∈ U := ft ▸ (h t ht).1
  have hz : z ∈ U := by
    have hfl : f l ∈ ({x,z} : Finset (Fin 4)) := pl ▸ (h l hl).2
    rcases Finset.mem_insert.mp hfl with fl | fl
    · have hsub : ({i,j,l} : Finset (Fin 12)) ⊆ S.filter (fun v => f v = x) := by
        simp [Finset.insert_subset_iff, hi, hj, hl, fi, fj, fl]
      have hle := Finset.card_le_card hsub
      rw [hc, quota x hx, hs] at hle
      omega
    · exact (Finset.mem_singleton.mp fl) ▸ (h l hl).1
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · rw [hw]
    simp [Finset.insert_subset_iff, hx, hy, hz]
  · exact le_of_eq (hu.trans ok.1.symm)
