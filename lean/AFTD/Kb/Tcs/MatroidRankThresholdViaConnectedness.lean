import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidConnected

/-!
# matroid_rank_threshold_via_connectedness

Topic: algorithms   Node: 38f1e372c3a6

Provenance: helper lemma. Open problem OP-1998 and Theorem 4.1 of https://arxiv.org/abs/2611.23624. Parallel basis-finding lower and upper bounds: https://arxiv.org/abs/2507.08194 and https://arxiv.org/abs/2606.24845. Experiment 44378 tests the forward reduction.

Given a loopless matroid on a finite nonempty full ground set and any positive threshold k, one can construct a matroid on the same elements and one new point. Its connectedness says that the original rank is at least k. A query on Q asks the original oracle about the old elements of Q and checks that the total size including the new point is at most k.
-/

open Set

private theorem rank_cut_make {α : Type*} [Finite α] (P : Matroid α) (k : ℕ) :
    ∃ N : Matroid α, N.E = P.E ∧ ∀ I : Set α, N.Indep I ↔ P.Indep I ∧ I.ncard ≤ k := by
  let A := IndepMatroid.ofFinite P.E.toFinite (fun I => P.Indep I ∧ I.ncard ≤ k)
    (by simp) (fun {_ _} hJ hIJ => ⟨hJ.1.subset hIJ, (ncard_le_ncard hIJ).trans hJ.2⟩)
    (by
      intro I J hI hJ hlt
      have he : I.encard < J.encard := by
        rw [← I.toFinite.cast_ncard_eq, ← J.toFinite.cast_ncard_eq]
        exact_mod_cast hlt
      obtain ⟨e,⟨heJ,heI⟩,hind⟩ := hI.1.exists_insert_of_encard_lt hJ.1 he
      exact ⟨e,heJ,heI,hind,(ncard_insert_le e I).trans ((Nat.succ_le_of_lt hlt).trans hJ.2)⟩)
    (fun {_} hI => hI.1.subset_ground)
  exact ⟨A.matroid,rfl,fun _ => Iff.rfl⟩

private theorem rank_cut_connected {α : Type*} [Finite α] {P N : Matroid α} {k : ℕ}
    (hk : 0 < k) (hn : N.E = P.E)
    (hi : ∀ I : Set α, N.Indep I ↔ P.Indep I ∧ I.ncard ≤ k)
    (hloop : ∀ x ∈ P.E, P.Indep {x}) {J : Set α} (hJ : P.Indep J) (hj : k < J.ncard) :
    matroid_connected N := by
  classical
  intro x hx y hy
  by_cases hxy : x = y
  · exact Or.inl hxy
  right
  have hs (z : α) (hz : z ∈ N.E) : N.Indep {z} :=
    (hi _).mpr ⟨hloop z (hn ▸ hz),by simpa using Nat.succ_le_of_lt hk⟩
  by_cases hpair : N.Indep {x,y}
  · obtain ⟨B,hB,hsub⟩ := ((hi _).mp hpair).1.exists_isBase_superset
    obtain ⟨D,hD,hJD⟩ := hJ.exists_isBase_superset
    have hbig : k+1 ≤ B.ncard := by
      rw [hB.ncard_eq_ncard_of_isBase hD]
      exact (Nat.succ_le_of_lt hj).trans (ncard_le_ncard hJD)
    obtain ⟨C,hxys,hCB,hcard⟩ := exists_subsuperset_card_eq hsub
      (le_trans ((hi _).mp hpair).2 (Nat.le_succ k)) hbig
    have hCP := hB.indep.subset hCB
    have hC : N.IsCircuit C := by
      apply Matroid.isCircuit_iff_forall_ssubset.mpr
      refine ⟨N.dep_of_not_indep (fun h => ?_) (hn ▸ hCP.subset_ground),?_⟩
      · have := ((hi _).mp h).2; omega
      · intro I hI
        exact (hi _).mpr ⟨hCP.subset hI.subset,by have := Set.ncard_lt_ncard hI; omega⟩
    exact ⟨C,hC,hxys (by simp),hxys (by simp)⟩
  · have hd := N.dep_of_not_indep hpair (insert_subset hx (singleton_subset_iff.mpr hy))
    obtain ⟨C,hCsub,hC⟩ := hd.exists_isCircuit_subset
    refine ⟨C,hC,?_,?_⟩
    · by_contra hxx
      apply hC.not_indep ((hs y hy).subset ?_)
      intro z hz
      exact (hCsub hz).resolve_left (by rintro rfl; exact hxx hz)
    · by_contra hyy
      apply hC.not_indep ((hs x hx).subset ?_)
      intro z hz
      exact (hCsub hz).resolve_right (by rintro rfl; exact hyy hz)

theorem matroid_rank_threshold_via_connectedness {α : Type*} [Finite α] [Nonempty α]
    (M : Matroid α) (hE : M.E = Set.univ) (hloop : ∀ x : α, M.Indep {x}) (k : ℕ) (hk : 0 < k) :
    ∃ N : Matroid (α ⊕ Unit), N.E = Set.univ ∧
      (∀ Q : Set (α ⊕ Unit), N.Indep Q ↔ M.Indep (Sum.inl ⁻¹' Q) ∧ Q.ncard ≤ k) ∧
      (matroid_connected N ↔ ∃ I : Set α, M.Indep I ∧ k ≤ I.ncard) := by
  classical
  let P := M.sum (Matroid.freeOn (univ : Set Unit))
  let z : α ⊕ Unit := Sum.inr ()
  have hp : P.E = univ := by
    ext e; cases e <;> simp [P,hE]
  have hor (I : Set (α ⊕ Unit)) : P.Indep I ↔ M.Indep (Sum.inl ⁻¹' I) := by simp [P]
  have hsing (e : α ⊕ Unit) (_ : e ∈ P.E) : P.Indep {e} := by
    rw [hor]
    cases e with
    | inl x => simpa [Set.preimage] using hloop x
    | inr x => simp [Set.preimage]
  obtain ⟨N,hN,hi⟩ := rank_cut_make P k
  refine ⟨N,hN.trans hp, fun Q => (hi Q).trans (and_congr_left fun _ => hor Q),?_⟩
  constructor
  · intro hc
    by_contra! hsmall
    let x : α := Classical.arbitrary α
    have he (e : α ⊕ Unit) : e ∈ N.E := (hN.trans hp) ▸ trivial
    rcases hc z (he z) (.inl x) (he _) with h | ⟨C,hC,hz,_⟩
    · simp [z] at h
    have hCI := hC.sdiff_singleton_indep hz
    have hpre : Sum.inl ⁻¹' (C \ {z}) = (Sum.inl ⁻¹' C : Set α) := by ext; simp [z]
    have hMC : M.Indep (Sum.inl ⁻¹' C) := hpre ▸ (hor _).mp ((hi _).mp hCI).1
    apply hC.not_indep ((hi _).mpr ⟨(hor _).mpr hMC,?_⟩)
    have ha : C ⊆ insert z (Sum.inl '' (Sum.inl ⁻¹' C : Set α)) := by
      rintro (e | ⟨⟩) heC
      · exact Or.inr ⟨e,heC,rfl⟩
      · exact Or.inl rfl
    have hh := (ncard_le_ncard ha).trans (ncard_insert_le z _)
    rw [ncard_image_of_injective _ Sum.inl_injective] at hh
    have := hsmall _ hMC
    omega
  · rintro ⟨I,hI,hcard⟩
    let J : Set (α ⊕ Unit) := insert z (Sum.inl '' I)
    have hpre : Sum.inl ⁻¹' J = I := by ext; simp [J,z]
    have hz : z ∉ (Sum.inl '' I : Set (α ⊕ Unit)) := by simp [z]
    apply rank_cut_connected hk hN hi hsing ((hor J).mpr (hpre ▸ hI))
    simpa [J,Set.ncard_insert_of_notMem hz,Set.ncard_image_of_injective _ Sum.inl_injective] using hcard
