import AFTD.Prelude
import AFTD.Kb.Tcs.IsMdsCode

/-!
# mds_code_two_coordinate_separation

Topic: information   Node: dced984d03ea

Provenance: helper lemma. arXiv:2611.30048 Conjecture 2 (OP-2246)

In a linear MDS code of length n and dimension k over a finite field with decidable equality, if 2 ≤ k ≤ n then for every ordered pair of distinct coordinate positions i,j there is a word taking values 1 at i and 0 at j.
-/

open Finset

theorem mds_code_two_coordinate_separation
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} {C : Subspace F (Fin n → F)}
    (hm : is_mds_code n k C) (hk : 2 ≤ k) (hn : k ≤ n)
    (i j : Fin n) (hij : i ≠ j) :
    ∃ u ∈ C, u i = 1 ∧ u j = 0 := by
  obtain ⟨S, hS, _, hcard⟩ := exists_subsuperset_card_eq
    (subset_univ ({i,j} : Finset (Fin n))) (n := k) (by rwa [card_pair hij])
      (by simpa using hn)
  have hi : i ∈ S := hS (by simp)
  have hj : j ∈ S := hS (by simp)
  let π : C →ₗ[F] (S → F) := (LinearMap.funLeft F F (fun x : S => x.val)).comp C.subtype
  have hinj : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    apply Subtype.ext
    change u.val = 0
    by_contra hne
    have hs : (univ.filter fun t => u.val t ≠ 0) ⊆ Sᶜ := by
      intro t ht
      apply mem_compl.mpr
      intro hmem
      exact (mem_filter.mp ht).2 (congrFun hu ⟨t, hmem⟩)
    have hc := card_le_card hs
    rw [card_compl, Fintype.card_fin, hcard] at hc
    exact (Nat.not_succ_le_self _) ((hm.2 _ u.property hne).trans hc)
  have hsurj : Function.Surjective π :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hm.1, Module.finrank_pi, Fintype.card_coe, hcard])).mp hinj
  obtain ⟨u, hu⟩ := hsurj (fun t => if t.val = i then 1 else 0)
  refine ⟨u.val, u.property, ?_, ?_⟩
  · exact (congrFun hu ⟨i, hi⟩).trans (if_pos rfl)
  · exact (congrFun hu ⟨j, hj⟩).trans (if_neg hij.symm)
