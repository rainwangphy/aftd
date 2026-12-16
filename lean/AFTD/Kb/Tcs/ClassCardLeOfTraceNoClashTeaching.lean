import AFTD.Prelude
import AFTD.Kb.Tcs.HasTraceNoClashTeaching

/-!
# class_card_le_of_trace_no_clash_teaching

Topic: learning   Node: a2239ade0145

Provenance: helper lemma. Serves stable_compression_le_trace_no_clash_teaching_log (OP-3800); the standard count for non-clashing teaching.

Let X be a finite set with n elements, H a set of functions X → Bool and p ≤ n a natural number. If has_trace_no_clash_teaching H p, then H has at most C(n,p)·2^p members. has_trace_no_clash_teaching H p means: for every finite U ⊆ X separately, there is a map T from functions U → Bool to finite subsets of U such that, over the restrictions of members of H to U, every T(g) has at most p points and any two distinct restrictions g, h differ at some point of T(g) ∪ T(h).
-/

theorem class_card_le_of_trace_no_clash_teaching {X : Type*} [Fintype X] (H : Set (X → Bool)) (p : ℕ)
    (hp : p ≤ Fintype.card X) (ht : has_trace_no_clash_teaching H p) :
    H.ncard ≤ (Fintype.card X).choose p * 2 ^ p := by
  classical
  obtain ⟨T, hT1, hT2⟩ := ht Finset.univ
  let r : (X → Bool) → (↥(Finset.univ : Finset X) → Bool) := fun h => (Finset.univ : Finset X).restrict h
  have key : ∀ h : X → Bool, ∃ V : Finset X, h ∈ H →
      (T (r h)).image Subtype.val ⊆ V ∧ V.card = p := by
    intro h
    by_cases hh : h ∈ H
    · obtain ⟨V, h1, _, h2⟩ := Finset.exists_subsuperset_card_eq
        (Finset.subset_univ ((T (r h)).image Subtype.val))
        (Finset.card_image_le.trans (hT1 _ ⟨h, hh, rfl⟩)) (by simpa using hp)
      exact ⟨V, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h' => absurd h' hh⟩
  choose V hV using key
  let B : Finset (Σ _ : Finset X, Finset X) :=
    (Finset.powersetCard p Finset.univ).sigma (fun V => V.powerset)
  have hB : B.card = (Fintype.card X).choose p * 2 ^ p := by
    rw [Finset.card_sigma, Finset.sum_congr rfl (g := fun _ => 2 ^ p), Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
    intro V hV
    rw [Finset.card_powerset, (Finset.mem_powersetCard.1 hV).2]
  rw [← hB, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun h => ⟨V h, (V h).filter (fun x => h x = true)⟩) ?_ ?_ (Set.toFinite _)
  · intro h hh
    simp only [B, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_powersetCard,
      Finset.mem_powerset]
    exact ⟨⟨Finset.subset_univ _, (hV h hh).2⟩, Finset.filter_subset _ _⟩
  · intro g hg h hh heq
    simp only [Sigma.mk.injEq] at heq
    obtain ⟨e1, e2⟩ := heq
    have e2 := eq_of_heq e2
    by_contra hne
    have hne' : r g ≠ r h := fun he => hne (funext fun x => congrFun he ⟨x, Finset.mem_univ x⟩)
    obtain ⟨x, hx, hd⟩ := hT2 _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩ hne'
    have xV : x.1 ∈ V g := by
      rcases hx with hx | hx
      · exact (hV g hg).1 (Finset.mem_image_of_mem _ hx)
      · rw [e1]; exact (hV h hh).1 (Finset.mem_image_of_mem _ hx)
    have := congrArg (fun F => x.1 ∈ F) e2
    simp only [Finset.mem_filter, xV, e1 ▸ xV, true_and, eq_iff_iff] at this
    exact hd (Bool.eq_iff_iff.2 this)
