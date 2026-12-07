import AFTD.Prelude
import AFTD.Kb.Tcs.IsAadFamily

/-!
# aad_quotient_nonzero_vector_degree_le

Topic: combinatorics   Node: 2a4be795980a

Provenance: helper lemma. arXiv:2612.03583 Lemma 2.1 (iii)

Let F be a field, V a vector space over F, and ℱ an [n, k, L]-AAD family in V. For every member U ∈ ℱ and every nonzero vector y in the quotient space V ⧸ U, the number of members W ∈ ℱ with W ≠ U such that y lies in the image of W under the quotient map U.mkQ is at most L.
-/

open scoped Classical Pointwise in
private lemma aad_quotient_nonzero_vector_degree_le_aux
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (n k L : ℕ) (ℱ : Finset (Submodule F V))
    (hAAD : is_aad_family n k L ℱ)
    (U : Submodule F V) (hU : U ∈ ℱ)
    (y : V ⧸ U) (hy : y ≠ 0) :
    (ℱ.filter (fun W => W ≠ U ∧ y ∈ Submodule.map U.mkQ W)).card ≤ L := by
  obtain ⟨-, -, hdeg⟩ := hAAD
  obtain ⟨v, hvq⟩ := Submodule.mkQ_surjective U y
  have hzero : ∀ a : V, U.mkQ a = 0 ↔ a ∈ U := by
    intro a
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hv : v ∉ U := by
    intro hvU
    apply hy
    rw [← hvq, (hzero v).mpr hvU]
  have hequiv : ∀ W : Submodule F V,
      y ∈ Submodule.map U.mkQ W ↔ ((v +ᵥ (U : Set V)) ∩ (W : Set V)).Nonempty := by
    intro W
    constructor
    · intro h
      rw [Submodule.mem_map] at h
      obtain ⟨w, hwW, hwq⟩ := h
      have hmem : w - v ∈ U := by
        rw [← hzero (w - v), map_sub, hwq, hvq, sub_self]
      refine ⟨w, ?_, hwW⟩
      rw [Set.mem_vadd_set]
      exact ⟨w - v, hmem, by simp⟩
    · rintro ⟨w, hwv, hwW⟩
      rw [Set.mem_vadd_set] at hwv
      obtain ⟨u, huU, hvu⟩ := hwv
      rw [Submodule.mem_map]
      refine ⟨w, hwW, ?_⟩
      have hu0 : U.mkQ u = 0 := (hzero u).mpr huU
      rw [← hvu]
      simp only [vadd_eq_add, map_add, hu0, add_zero, hvq]
  have hQU : ¬ ((v +ᵥ (U : Set V)) ∩ (U : Set V)).Nonempty := by
    rintro ⟨w, hwv, hwU⟩
    rw [Set.mem_vadd_set] at hwv
    obtain ⟨u, huU, hvu⟩ := hwv
    apply hv
    have : v = w - u := by rw [← hvu]; simp
    rw [this]
    exact U.sub_mem hwU huU
  have hfilter : ℱ.filter (fun W => W ≠ U ∧ y ∈ Submodule.map U.mkQ W)
      = ℱ.filter (fun (W : Submodule F V) => ((v +ᵥ (U : Set V)) ∩ (↑W : Set V)).Nonempty) := by
    apply Finset.filter_congr
    intro W hW
    rw [hequiv W]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      intro hWU
      rw [hWU] at h
      exact hQU h
  have hAB : (ℱ.filter (fun (W : Submodule F V) => ((v +ᵥ (U : Set V)) ∩ (↑W : Set V)).Nonempty)).card
      = ((do let a ← ℱ; pure (↑a : Set V)).filter
          (fun W => ((v +ᵥ (U : Set V)) ∩ W).Nonempty)).card := by
    have hmemdo : ∀ x : Set V,
        x ∈ (do let a ← ℱ; pure (↑a : Set V)) ↔ ∃ a ∈ ℱ, (↑a : Set V) = x := by
      intro x; simp
    apply Finset.card_bij (fun (W : Submodule F V) _ => (↑W : Set V))
    · intro W hW
      rw [Finset.mem_filter] at hW ⊢
      exact ⟨(hmemdo _).mpr ⟨W, hW.1, rfl⟩, hW.2⟩
    · intro W1 _ W2 _ h
      exact SetLike.coe_injective h
    · intro b hb
      rw [Finset.mem_filter] at hb
      obtain ⟨hbd, hbQ⟩ := hb
      obtain ⟨a, haℱ, haeq⟩ := (hmemdo b).mp hbd
      refine ⟨a, ?_, haeq⟩
      rw [Finset.mem_filter]
      exact ⟨haℱ, by rw [haeq]; exact hbQ⟩
  rw [hfilter, hAB]
  exact hdeg U hU v hv

open scoped Classical in
/-- In the quotient modulo U ∈ ℱ, each nonzero vector lies in at most L projected members of an AAD family. -/
theorem aad_quotient_nonzero_vector_degree_le
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (n k L : ℕ) (ℱ : Finset (Submodule F V))
    (hAAD : is_aad_family n k L ℱ)
    (U : Submodule F V) (hU : U ∈ ℱ)
    (y : V ⧸ U) (hy : y ≠ 0) :
    (ℱ.filter (fun W => W ≠ U ∧ y ∈ Submodule.map U.mkQ W)).card ≤ L := aad_quotient_nonzero_vector_degree_le_aux n k L ℱ hAAD U hU y hy
