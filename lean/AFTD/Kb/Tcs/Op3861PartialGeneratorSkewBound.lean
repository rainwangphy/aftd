import AFTD.Prelude
import AFTD.Kb.Tcs.IsMaximalIntersectingPermFamily
import AFTD.Kb.Tcs.MinPermGeneratorCard
import AFTD.Kb.Tcs.PermAgreementClosure
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.HammingProductSkewGeneralBound
import AFTD.Kb.Tcs.FiniteCloseSkewBoundOfSkewBound
import AFTD.Kb.Tcs.F

/-!
# op_3861_partial_generator_skew_bound

Topic: combinatorics   Node: 508b064b6439

Provenance: formalization of a published result. Source: arXiv:1408.2559, Proposition 3.1

For every natural number n ≥ 1 and every finite set F of permutations of Fin n satisfying is_maximal_intersecting_perm_family F, the minimum generator cardinality min_perm_generator_card F is at most 2 ^ (n - 1).
-/

lemma op_3861_hammingDist_le_sub_one_iff_exists_eq {n : ℕ} (hn : 1 ≤ n) (x y : Fin n → Fin n) :
    hammingDist x y ≤ n - 1 ↔ ∃ j : Fin n, x j = y j := by
  change (Finset.univ.filter (fun j => x j ≠ y j)).card ≤ n - 1 ↔ ∃ j : Fin n, x j = y j
  have h_card_univ : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  constructor
  · intro h
    by_contra hno
    have h_all : ∀ j : Fin n, x j ≠ y j := by
      intro j hj; exact hno ⟨j, hj⟩
    have h_eq : (Finset.univ.filter (fun j => x j ≠ y j)) = Finset.univ := by
      ext j; simp [h_all j]
    rw [h_eq, h_card_univ] at h
    omega
  · rintro ⟨j, hj⟩
    have h_ne : (Finset.univ.filter (fun j => x j ≠ y j)) ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro heq
      have : j ∈ Finset.univ.filter (fun j => x j ≠ y j) := by rw [heq]; exact Finset.mem_univ j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this hj
    have h_lt := Finset.card_lt_card h_ne
    rw [h_card_univ] at h_lt
    omega

lemma op_3861_add_one_le_hammingDist_iff_not_exists_eq {n : ℕ} (hn : 1 ≤ n) (x y : Fin n → Fin n) :
    (n - 1) + 1 ≤ hammingDist x y ↔ ¬ ∃ j : Fin n, x j = y j := by
  rw [Nat.sub_add_cancel hn]
  change n ≤ (Finset.univ.filter (fun j => x j ≠ y j)).card ↔ ¬ ∃ j : Fin n, x j = y j
  have h_card_univ : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  constructor
  · intro h ⟨j, hj⟩
    have h_ne : (Finset.univ.filter (fun j => x j ≠ y j)) ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro heq
      have : j ∈ Finset.univ.filter (fun j => x j ≠ y j) := by rw [heq]; exact Finset.mem_univ j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this hj
    have h_lt := Finset.card_lt_card h_ne
    rw [h_card_univ] at h_lt
    omega
  · intro h
    have h_all : ∀ j : Fin n, x j ≠ y j := by
      intro j hj; exact h ⟨j, hj⟩
    have h_eq : (Finset.univ.filter (fun j => x j ≠ y j)) = Finset.univ := by
      ext j; simp [h_all j]
    rw [h_eq, h_card_univ]

lemma op_3861_skew_general_bound_on_funcs (n : ℕ) (hn : 2 ≤ n) :
    let r := n - 1
    ∀ (m : ℕ) (a b : Fin m → Fin n → Fin n),
      (∀ (i : Fin m), ¬ ∃ j : Fin n, a i j = b i j) →
      (∀ (i j : Fin m), i < j → ∃ l : Fin n, a i l = b j l) →
      m ≤ 2 ^ (r + 1) := by
  intro r m a b hfar hskew
  have hr : r < n := Nat.sub_lt (by omega) (by omega)
  have hq : ∀ i : Fin n, 2 ≤ (fun _ : Fin n => n) i := fun _ => hn
  have h1 : ∀ i : Fin m, r + 1 ≤ hammingDist (a i) (b i) := by
    intro i
    have hn1 : 1 ≤ n := by omega
    rw [op_3861_add_one_le_hammingDist_iff_not_exists_eq hn1]
    exact hfar i
  have h2 : ∀ (i j : Fin m), i < j → hammingDist (a i) (b j) ≤ r := by
    intro i j hij
    have hn1 : 1 ≤ n := by omega
    rw [op_3861_hammingDist_le_sub_one_iff_exists_eq hn1]
    exact hskew i j hij
  exact hamming_product_skew_general_bound n r (fun _ => n) hq hr a b h1 h2

lemma op_3861_exists_min_generator {n : ℕ} (F : Finset (Equiv.Perm (Fin n)))
    (hF : is_maximal_intersecting_perm_family F) :
    ∃ A ⊆ F, perm_agreement_closure A = F ∧
      A.card = min_perm_generator_card F ∧
      ∀ π ∈ A, perm_agreement_closure (A.erase π) ≠ F := by
  have h_nonempty : {k | ∃ A ⊆ F, perm_agreement_closure A = F ∧ A.card = k}.Nonempty := by
    use F.card
    exact ⟨F, Finset.Subset.refl F, hF, rfl⟩
  have h_mem := Nat.sInf_mem h_nonempty
  rcases h_mem with ⟨A, hAF, hA_gen, hA_card⟩
  have h_eq : A.card = min_perm_generator_card F := hA_card
  refine ⟨A, hAF, hA_gen, h_eq, ?_⟩
  intro π hπ h_erase
  have h_lt : (A.erase π).card < A.card := Finset.card_erase_lt_of_mem hπ
  have h_in : (A.erase π).card ∈ {k | ∃ A ⊆ F, perm_agreement_closure A = F ∧ A.card = k} := by
    exact ⟨A.erase π, Finset.Subset.trans (Finset.erase_subset π A) hAF, h_erase, rfl⟩
  have h_le := Nat.sInf_le h_in
  omega

lemma op_3861_exists_witness_of_erase_ne {n : ℕ} {F A : Finset (Equiv.Perm (Fin n))}
    (hF : is_maximal_intersecting_perm_family F) (hAF : A ⊆ F) (hA_gen : perm_agreement_closure A = F)
    (π : Equiv.Perm (Fin n)) (hπ : π ∈ A) (hne : perm_agreement_closure (A.erase π) ≠ F) :
    ∃ σ : Equiv.Perm (Fin n), (∀ j : Fin n, σ j ≠ π j) ∧ (∀ τ ∈ A.erase π, ∃ j : Fin n, σ j = τ j) := by
  have hsub : F ⊆ perm_agreement_closure (A.erase π) := by
    have h_sub' : A.erase π ⊆ F := Finset.Subset.trans (Finset.erase_subset π A) hAF
    intro x hx
    simp only [perm_agreement_closure, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro τ hτ
    have hτF : τ ∈ F := h_sub' hτ
    have h_in_F_clos : x ∈ perm_agreement_closure F := by rw [hF]; exact hx
    simp only [perm_agreement_closure, Finset.mem_filter, Finset.mem_univ, true_and] at h_in_F_clos
    exact h_in_F_clos τ hτF
  have h_not_sub : ¬ perm_agreement_closure (A.erase π) ⊆ F := by
    intro h
    exact hne (Finset.Subset.antisymm h hsub)
  rcases Finset.not_subset.mp h_not_sub with ⟨σ, hσ_clos, hσ_not_F⟩
  rw [← hA_gen] at hσ_not_F
  simp only [perm_agreement_closure, Finset.mem_filter, Finset.mem_univ, true_and] at hσ_clos hσ_not_F
  have h_disj_some : ∃ τ₀ ∈ A, ∀ j : Fin n, σ j ≠ τ₀ j := by
    by_contra hc
    apply hσ_not_F
    intro τ hτ
    by_contra hj
    apply hc
    exact ⟨τ, hτ, fun j hj_eq => hj ⟨j, hj_eq⟩⟩
  rcases h_disj_some with ⟨τ₀, hτ₀, h_disj⟩
  have h_eq_pi : τ₀ = π := by
    by_contra h_neq
    have h_in_erase : τ₀ ∈ A.erase π := Finset.mem_erase.mpr ⟨h_neq, hτ₀⟩
    rcases hσ_clos τ₀ h_in_erase with ⟨j, hj⟩
    exact h_disj j hj
  subst h_eq_pi
  exact ⟨σ, h_disj, hσ_clos⟩

lemma op_3861_perm_intersect_of_mem_maximal {n : ℕ} {F : Finset (Equiv.Perm (Fin n))}
    (hF : is_maximal_intersecting_perm_family F) {π₁ π₂ : Equiv.Perm (Fin n)}
    (h1 : π₁ ∈ F) (h2 : π₂ ∈ F) : ∃ j : Fin n, π₁ j = π₂ j := by
  have h1' : π₁ ∈ perm_agreement_closure F := by rw [hF]; exact h1
  simp only [perm_agreement_closure, Finset.mem_filter, Finset.mem_univ, true_and] at h1'
  exact h1' π₂ h2

/-- Every inclusion-maximal pairwise intersecting family in S_n has a generating subfamily of size at most 2^(n-1). -/
theorem op_3861_partial_generator_skew_bound (n : ℕ) (hn : 1 ≤ n) (F : Finset (Equiv.Perm (Fin n))) (hF : is_maximal_intersecting_perm_family F) : min_perm_generator_card F ≤ 2 ^ (n - 1) := by
  by_cases hn2 : n ≤ 1
  · have hn1 : n = 1 := by omega
    subst hn1
    have h_card_univ : Fintype.card (Equiv.Perm (Fin 1)) = 1 := by
      rw [Fintype.card_perm, Fintype.card_fin, Nat.factorial_one]
    have hF_card : F.card ≤ 1 := by
      have := F.card_le_univ
      rw [h_card_univ] at this
      exact this
    have h_le : min_perm_generator_card F ≤ F.card := by
      dsimp [min_perm_generator_card]
      apply csInf_le
      · exact ⟨0, fun x hx => Nat.zero_le x⟩
      · exact ⟨F, Finset.Subset.refl F, hF, rfl⟩
    omega
  · have hn_ge_2 : 2 ≤ n := by omega
    rcases op_3861_exists_min_generator F hF with ⟨A, hAF, hA_gen, hA_card, hA_min⟩
    set k := A.card
    let f : Fin k → Equiv.Perm (Fin n) := fun i => (A.equivFin.symm i).1
    have hf_mem : ∀ i, f i ∈ A := fun i => (A.equivFin.symm i).2
    have hf_inj : Function.Injective f := by
      intro i j hij
      have : A.equivFin.symm i = A.equivFin.symm j := Subtype.ext hij
      exact A.equivFin.symm.injective this
    have h_wit : ∀ i : Fin k, ∃ σ : Equiv.Perm (Fin n),
        (∀ j : Fin n, σ j ≠ (f i) j) ∧ (∀ τ ∈ A.erase (f i), ∃ j : Fin n, σ j = τ j) := by
      intro i
      exact op_3861_exists_witness_of_erase_ne hF hAF hA_gen (f i) (hf_mem i) (hA_min (f i) (hf_mem i))
    choose w_perm hw_disj hw_cross using h_wit
    let V := Fin n → Fin n
    let R : V → V → Prop := fun x y => ∃ j : Fin n, x j = y j
    have hsym : ∀ x y : V, R x y → R y x := fun x y ⟨j, hj⟩ => ⟨j, hj.symm⟩
    let v : Fin k → V := fun i => ⇑(f i)
    let w : Fin k → V := fun i => ⇑(w_perm i)
    have hclose : ∀ i j : Fin k, R (v i) (v j) := by
      intro i j
      exact op_3861_perm_intersect_of_mem_maximal hF (hAF (hf_mem i)) (hAF (hf_mem j))
    have hfar : ∀ i : Fin k, ¬ R (v i) (w i) := by
      intro i ⟨j, hj⟩
      exact hw_disj i j hj.symm
    have hcross : ∀ i j : Fin k, i < j → R (v i) (w j) := by
      intro i j hij
      have hne : i ≠ j := ne_of_lt hij
      have h_in_erase : f i ∈ A.erase (f j) := by
        rw [Finset.mem_erase]
        refine ⟨?_, hf_mem i⟩
        intro heq
        exact hne (hf_inj heq)
      rcases hw_cross j (f i) h_in_erase with ⟨l, hl⟩
      exact ⟨l, hl.symm⟩
    have hGeneral : ∀ (m : ℕ) (a b : Fin m → V),
        (∀ i, ¬ R (a i) (b i)) → (∀ i j, i < j → R (a i) (b j)) → m ≤ 2 ^ ((n - 1) + 1) := by
      exact op_3861_skew_general_bound_on_funcs n hn_ge_2
    have h_k_le : k ≤ 2 ^ (n - 1) :=
      finite_close_skew_bound_of_skew_bound R hsym (n - 1) k v w hclose hfar hcross hGeneral
    rw [← hA_card]
    exact h_k_le
