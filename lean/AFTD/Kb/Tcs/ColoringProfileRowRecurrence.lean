import AFTD.Prelude

/-!
# coloring_profile_row_recurrence

Topic: information   Node: 52f5e7b5e682

Provenance: helper lemma. Whole-row refinement toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

If W satisfies the negative-activity recurrence for the rows F, then for any symbol set T and any row I in F, W(T) equals W(T outside I) minus z times the sum over x in T ∩ I of W(T outside all rows containing x).
-/

open Finset in
theorem coloring_profile_row_recurrence
    {q : ℕ} {F : Finset (Finset (Fin q))} {z : ℝ}
    {W : Finset (Fin q) → ℝ}
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
    (T I : Finset (Fin q)) (hi : I ∈ F) :
    W T = W (T \ I) - z * ∑ x ∈ T ∩ I, W (T \ (F.filter (fun J => x ∈ J)).biUnion id) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases (T ∩ I).eq_empty_or_nonempty with he|⟨x,hx⟩
    · have heq : T \ I = T := by
        ext y
        simp only [mem_sdiff]
        exact and_iff_left_of_imp fun hy hj => (notMem_empty y) (he ▸ mem_inter.mpr ⟨hy,hj⟩)
      simp [he,heq]
    obtain ⟨hxt,hxi⟩ := mem_inter.mp hx
    have hr := recW (T.erase x) x (notMem_erase x T)
    rw [insert_erase hxt] at hr
    have hs (U : Finset (Fin q)) (hu : x ∈ U) : T.erase x \ U = T \ U := by
      ext y
      simp only [mem_sdiff,mem_erase]
      grind
    have hv (y : Fin q) (hy : y ∈ I) :
        T.erase x \ (F.filter (fun J => y ∈ J)).biUnion id =
          T \ (F.filter (fun J => y ∈ J)).biUnion id :=
      hs _ (mem_biUnion.mpr ⟨I,mem_filter.mpr ⟨hi,hy⟩,hxi⟩)
    have hti : T.erase x ∩ I = (T ∩ I).erase x := by ext; simp
    have hu := ih _ (erase_ssubset hxt)
    have sm : (∑ y ∈ (T ∩ I).erase x, W (T.erase x \ (F.filter (fun J => y ∈ J)).biUnion id)) =
        ∑ y ∈ (T ∩ I).erase x, W (T \ (F.filter (fun J => y ∈ J)).biUnion id) :=
      sum_congr rfl fun y hy => congrArg W (hv y (mem_inter.mp (mem_of_mem_erase hy)).2)
    rw [hs I hxi,hti,sm] at hu
    rw [hr,hv x hxi,hu,← sum_erase_add _ _ hx]
    ring
