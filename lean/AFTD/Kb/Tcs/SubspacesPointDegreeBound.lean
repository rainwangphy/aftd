import AFTD.Prelude
import AFTD.Kb.Tcs.SubspacesPointDegreeBoundBase

/-!
# subspaces_point_degree_bound

Topic: combinatorics   Node: f7a790c7b461

Provenance: formalization of a published result. Source: arXiv:2612.03583 Lemma 4.1

Let F be a finite field, and let r, t ≥ 1 be integers. Let E be a vector space over F of dimension (t + 1) * r. Let (V_i)_{i ∈ ι} be a finite family of subspaces of E of dimension t * r such that every nonzero vector of E belongs to V_i for at most t indices i. Then |ι| ≤ |F|^r + t.
-/

private lemma subspaces_point_degree_bound_exists_finrank {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {n : ℕ} (hn : n ≤ Module.finrank K V) :
    ∃ W : Submodule K V, Module.finrank K W = n := by
  classical
  let b := Module.finBasis K V
  refine ⟨Submodule.span K (Set.range (b ∘ Fin.castLE hn)), ?_⟩
  rw [finrank_span_eq_card]
  · simp
  · exact b.linearIndependent.comp _ (Fin.castLE_injective hn)

private lemma subspaces_point_degree_bound_exists_le_finrank {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (Q : Submodule K V) {n : ℕ}
    (hn : n ≤ Module.finrank K Q) :
    ∃ W : Submodule K V, W ≤ Q ∧ Module.finrank K W = n := by
  classical
  obtain ⟨W0, hW0⟩ := subspaces_point_degree_bound_exists_finrank (K := K) (V := ↥Q) (n := n) hn
  refine ⟨W0.map Q.subtype, ?_, ?_⟩
  · intro x hx
    rw [Submodule.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact y.2
  · rw [Submodule.finrank_map_subtype_eq]; exact hW0

open scoped Classical in
private theorem subspaces_point_degree_bound_aux
    {F : Type*} [Field F] [Fintype F] (r : ℕ) (hr : 1 ≤ r) :
    ∀ (t : ℕ), 1 ≤ t →
    ∀ {E ι : Type*} [AddCommGroup E] [Module F E] [Fintype ι]
      (hE : Module.finrank F E = (t + 1) * r)
      (V : ι → Submodule F E),
      (∀ i, Module.finrank F (V i) = t * r) →
      (∀ x : E, x ≠ 0 → (Finset.filter (fun i => x ∈ V i) Finset.univ).card ≤ t) →
      Fintype.card ι ≤ Fintype.card F ^ r + t := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht E ι _ _ _ hE V hdim hdeg
    rcases Nat.eq_or_lt_of_le ht with h1 | ht2
    · subst h1
      exact subspaces_point_degree_bound_base r hr (by simpa using hE) V
        (fun i => by simpa using hdim i) (by simpa using hdeg)
    · by_cases hcard : Fintype.card ι ≤ t
      · exact le_trans hcard (Nat.le_add_left t (Fintype.card F ^ r))
      · push Not at hcard
        have hEpos : 0 < Module.finrank F E := by
          rw [hE]; exact Nat.mul_pos (by omega) (by omega)
        haveI : FiniteDimensional F E := FiniteDimensional.of_finrank_pos hEpos
        have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
        let i₀ : ι := Classical.arbitrary ι
        let ι' := {j : ι // j ≠ i₀}
        let Q : ι' → Submodule F ↥(V i₀) := fun j => (V j.val).comap (V i₀).subtype
        have hQfin : ∀ j : ι', Module.finrank F (Q j) = Module.finrank F ↥(V i₀ ⊓ V j.val) := by
          intro j
          have h := Submodule.finrank_map_subtype_eq (V i₀) (Q j)
          rw [Submodule.map_comap_subtype] at h
          exact h.symm
        have hQge : ∀ j : ι', (t - 1) * r ≤ Module.finrank F (Q j) := by
          intro j
          rw [hQfin j]
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq (V i₀) (V j.val)
          have hle : Module.finrank F ↥(V i₀ ⊔ V j.val) ≤ Module.finrank F E :=
            Submodule.finrank_le _
          rw [hdim i₀, hdim j.val] at hsup
          rw [hE] at hle
          have h1 : (t + 1) * r = t * r + r := by ring
          have h2 : (t - 1) * r + r = t * r := by
            have hh := add_mul (t - 1) 1 r
            rw [Nat.sub_add_cancel (by omega : 1 ≤ t), one_mul] at hh
            exact hh.symm
          omega
        have hex : ∀ j : ι', ∃ W : Submodule F ↥(V i₀),
            W ≤ Q j ∧ Module.finrank F W = (t - 1) * r :=
          fun j => subspaces_point_degree_bound_exists_le_finrank (Q j) (hQge j)
        choose W hWle hWdim using hex
        have hE' : Module.finrank F ↥(V i₀) = ((t - 1) + 1) * r := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]
          exact hdim i₀
        have hWdeg : ∀ x : ↥(V i₀), x ≠ 0 →
            (Finset.filter (fun j : ι' => x ∈ W j) Finset.univ).card ≤ t - 1 := by
          intro x hx
          have hx0 : (x : E) ≠ 0 := by
            intro h
            exact hx (Subtype.ext h)
          set S := Finset.filter (fun i : ι => (x : E) ∈ V i) Finset.univ with hS
          set T := Finset.filter (fun j : ι' => (x : E) ∈ V j.val) Finset.univ with hT
          have hi₀S : i₀ ∈ S := by
            rw [hS, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, x.2⟩
          have hsub : Finset.filter (fun j : ι' => x ∈ W j) Finset.univ ⊆ T := by
            intro j hj
            rw [Finset.mem_filter] at hj
            rw [hT, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by simpa using (Submodule.mem_comap).mp (hWle j hj.2)⟩
          have hcard_le : (Finset.filter (fun j : ι' => x ∈ W j) Finset.univ).card ≤ T.card :=
            Finset.card_le_card hsub
          have hTcard : T.card ≤ t - 1 := by
            have himg_sub : T.image Subtype.val ⊆ S.erase i₀ := by
              intro i hi
              rw [Finset.mem_image] at hi
              obtain ⟨j, hjT, rfl⟩ := hi
              rw [Finset.mem_erase]
              rw [hT, Finset.mem_filter] at hjT
              exact ⟨j.2, by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hjT.2⟩⟩
            have h1 : T.card = (T.image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
            have h2 : (T.image Subtype.val).card ≤ (S.erase i₀).card := Finset.card_le_card himg_sub
            have h3 : (S.erase i₀).card = S.card - 1 := Finset.card_erase_of_mem hi₀S
            have h4 : S.card ≤ t := by rw [hS]; exact hdeg (x : E) hx0
            omega
          omega
        have hIH : Fintype.card ι' ≤ Fintype.card F ^ r + (t - 1) :=
          ih (t - 1) (by omega) (by omega) hE' W hWdim hWdeg
        have hcardrel : Fintype.card ι' = Fintype.card ι - 1 := Set.card_ne_eq i₀
        omega

open scoped Classical in
/-- Lemma 4.1: bound on the number of tr-dimensional subspaces of a (t+1)r-dimensional space with point degree at most t. -/
theorem subspaces_point_degree_bound
    {F E ι : Type*} [Field F] [Fintype F] [AddCommGroup E] [Module F E] [Fintype ι]
    (r t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hE : Module.finrank F E = (t + 1) * r)
    (V : ι → Submodule F E)
    (hdim : ∀ i : ι, Module.finrank F (V i) = t * r)
    (hdeg : ∀ x : E, x ≠ 0 → (Finset.filter (fun i => x ∈ V i) Finset.univ).card ≤ t) :
    Fintype.card ι ≤ Fintype.card F ^ r + t := by
  exact subspaces_point_degree_bound_aux r hr t ht hE V hdim hdeg
